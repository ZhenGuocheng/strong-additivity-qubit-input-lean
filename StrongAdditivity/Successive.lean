import StrongAdditivity.Midpoints
import StrongAdditivity.JointBasis

/-! # Successive partitions and the common basis respecting the original weight -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {M N F : I → SeqMat A} {δ : ℕ → ℝ}
variable [Fintype I]

namespace CentralFamily
variable (h : CentralFamily s D M)
include h

theorem process (hδ : ∀ j, 0 < δ j) (hi : s.Moderate (fun j => (δ j)⁻¹))
    (S : Finset I) : ∃ N F : I → SeqMat A, Midpoints s D M δ S N F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨M,M,h,fun i => Near.refl _ _,fun i j => le_rfl,by simp,by simp,by simp,by simp,by simp⟩
  | @insert k S hk ih =>
    obtain ⟨N,F,hn⟩ := ih
    exact hn.step hδ hi k

theorem successive (hδ : ∀ j, 0 < δ j) (hi : s.Moderate (fun j => (δ j)⁻¹)) :
    ∃ N F : I → SeqMat A, Midpoints s D M δ Finset.univ N F := h.process hδ hi _

end CentralFamily

namespace Midpoints
variable (h : Midpoints s D M δ Finset.univ N F)
include h

theorem all_error (i : I) (j : ℕ) : ‖N i j - F i j‖ ≤ δ j / 2 :=
  h.error i (Finset.mem_univ _) j

theorem op_bound (i : I) (j : ℕ) : ‖F i j‖ ≤ ‖M i j‖ + δ j / 2 := by
  have he := norm_sub_le (N i j) (N i j-F i j)
  rw [sub_sub_cancel] at he
  exact he.trans (add_le_add (h.contract i j) (h.all_error i j))

theorem weight_error (i : I) (j : ℕ) :
    HS (M i j * D j - F i j * D j) ≤
      HS (M i j * D j - N i j * D j) + δ j/2 * HS (D j) := by
  apply (HS_triangle _ (N i j * D j) _).trans
  apply add_le_add le_rfl
  rw [← Matrix.sub_mul]
  exact (HS_mul_left _ _).trans (mul_le_mul_of_nonneg_right (h.all_error i j) (HS_nonneg _))

theorem joint (j : ℕ) :
    ∃ U : BasisU (A j), ∃ d : A j → ℂ, ∃ z : I → A j → ℂ,
      inFrame U (D j) = diagonal d ∧ ∀ i, inFrame U (F i j) = diagonal (z i) := by
  let R := fun i : Option I => i.elim (D j) (fun k => F k j)
  have hm : ∀ i, (R i).IsHermitian := by
    rintro (_|i)
    · exact congrFun h.residual.self j
    · exact congrFun (h.herm i (Finset.mem_univ i)) j
  have hp : ∀ i k, R i * R k = R k * R i := by
    rintro (_|i) (_|k)
    · rfl
    · exact congrFun (h.weight k (Finset.mem_univ _)) j
    · exact congrFun (h.weight i (Finset.mem_univ _)).symm j
    · exact congrFun (h.pair i (Finset.mem_univ _) k (Finset.mem_univ _)) j
  obtain ⟨U,z,hz⟩ := joint_frame R hm hp
  exact ⟨U,z none,fun i => z (some i),hz none,fun i => hz (some i)⟩

end Midpoints

end StrongAdditivity
