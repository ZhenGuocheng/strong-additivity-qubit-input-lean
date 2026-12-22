import StrongAdditivity.Successive
import StrongAdditivity.MeshProduct

/-! # Common diagonal approximation for observables and their products -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {M N F : I → SeqMat A} {δ : ℕ → ℝ}
open Topology
variable [Fintype I] {C : ℝ} {d : ℕ}

namespace Midpoints

theorem vanishing (h : Midpoints s D M (s.spacing (d+3)) Finset.univ N F)
    (hc : ∀ j, HS (D j) ≤ C) (i : I) : VanishingHS (M i * D) (F i * D) :=
  (h.near i).vanishing.trans (midpoint_limit hc (h.all_error i))

theorem products (h : Midpoints s D M (s.spacing (d+3)) Finset.univ N F)
    (hm : CentralFamily s D M) (hc : ∀ j, HS (D j) ≤ C)
    (hb : ∀ᶠ j in atTop, ∀ i, ‖M i j‖ ≤ s.large j ^ d) (i k : I) :
    VanishingHS (M i * M k * D) (F i * F k * D) := by
  have he := hm.toAlmostFamily.product (fun l => (h.residual.control l).poly)
    (.refl _ _) h.near i k
  have hg (l : I) : ∀ᶠ j in atTop, ‖N l j‖ ≤ s.large j ^ d :=
    hb.mono fun j hj => (h.contract l j).trans (hj l)
  exact he.vanishing.trans (product_limit hc (hg i) (hg k) (h.all_error i) (h.all_error k))

end Midpoints

/-- Both the single observables and their two-factor products are approximated. -/
theorem CentralFamily.common_basis (h : CentralFamily s D M) (hc : ∀ j, HS (D j) ≤ C) :
    ∃ (F : I → SeqMat A) (U : (j : ℕ) → BasisU (A j))
      (g : (j : ℕ) → A j → ℂ) (z : (j : ℕ) → I → A j → ℂ),
      (∀ j, inFrame (U j) (D j) = diagonal (g j)) ∧
      (∀ j i, inFrame (U j) (F i j) = diagonal (z j i)) ∧
      (∀ i, VanishingHS (M i * D) (F i * D)) ∧
      ∀ i k, VanishingHS (M i * M k * D) (F i * F k * D) := by
  obtain ⟨d,hb⟩ := common_degree (fun i => (h.control i).poly)
  obtain ⟨N,F,hr⟩ := h.successive (s.spacing_pos (d+3)) (s.inv_spacing (d+3))
  choose U g z hu hz using hr.joint
  exact ⟨F,U,g,z,hu,hz,hr.vanishing hc,hr.products h hc hb⟩

end StrongAdditivity
