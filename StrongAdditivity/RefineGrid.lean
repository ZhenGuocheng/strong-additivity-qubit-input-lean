import StrongAdditivity.CentralFamily
import StrongAdditivity.MidpointGrid
import StrongAdditivity.GridSequence

/-! # One uniformly translated midpoint grid with the central weight held fixed -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {M N F : I → SeqMat A} {δ : ℕ → ℝ}

namespace CentralFamily
variable (h : CentralFamily s D M)
include h

theorem pinch (hf : P.pin D = D)
    (he : ∀ i, s.Near (M i * D) (P.pin (M i) * D)) :
    CentralFamily s D (fun i => P.pin (M i)) := by
  refine ⟨h.toAlmostFamily.transfer h.bound h.self (fun i => P.self (h.herm i))
    (fun i => P.poly (h.control i).poly) (.refl _ _) he,fun i => ?_⟩
  exact P.preserve hf (h.central i)

variable [Fintype I]

theorem refine_grid (hδ : ∀ j, 0 < δ j) (hi : s.Moderate (fun j => (δ j)⁻¹)) (k : I) :
    ∃ P : SeqPinch A, (∀ j, ‖M k j - P.rounded j‖ ≤ δ j / 2) ∧
      (∀ Z : SeqMat A, M k * Z = Z * M k → P.pin Z = Z) ∧
      P.pin D = D ∧ (∀ i, s.Near (M i * D) (P.pin (M i) * D)) ∧
      CentralFamily s D (fun i => P.pin (M i)) := by
  have hh (j : ℕ) : (M k j).IsHermitian := congrFun (h.herm k) j
  let U := fun j => (hh j).eigenvectorUnitary
  let d := fun j => (hh j).eigenvalues
  have hd : ∀ j, inFrame (U j) (M k j) = realDiag (d j) := fun j => hermitian_frame (hh j)
  obtain ⟨t,_,he⟩ := comm_grid (X := fun i => M i * D) (fun j => midValue (δ j)) hδ hi
    (fun i => h.bound.left (h.control i).poly) hd (h.toAlmostFamily.commute_test k)
  let P := gridSequence U d δ (fun j => midValue (δ j)) t
  have hf (Z : SeqMat A) (hz : M k * Z = Z * M k) : P.pin Z = Z :=
    funext fun j => grid_fixed (hd j) (Y := Z j) (congrFun hz j)
  have hD := hf D (h.central k).symm
  have hn (i : I) : s.Near (M i * D) (P.pin (M i) * D) := by
    rw [← SeqPinch.right_fixed hD]
    exact he i
  exact ⟨P,fun j => midpoint_norm (hδ j) (hd j) (t j),hf,hD,hn,h.pinch hD hn⟩

end CentralFamily

end StrongAdditivity
