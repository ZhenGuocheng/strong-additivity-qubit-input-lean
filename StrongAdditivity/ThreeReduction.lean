import StrongAdditivity.PeakIndependence
import StrongAdditivity.ThreeWeights

/-! # From the two boundary tests to the full simplex -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch

variable {J : Type} [Fintype J]

/-- On the three-column simplex, remove a nonzero boundary component.
The auxiliary and total qubits have the same off-diagonal logarithm. -/
def Removal (F : (J → ℝ) → ℝ) (L : (J → ℝ) →ₗ[ℝ] Q) : Prop :=
  Fintype.card J = 3 → Function.Injective L →
  ∀ u v, 0 ≤ u → 0 ≤ v → v ≠ 0 → (∃ i, v i = 0) →
    Reg (L u) → kappa (L (u+v)) = kappa (L u) → F (u+v) ≤ F u

theorem simplex_bound {F : (J → ℝ) → ℝ} {L : (J → ℝ) →ₗ[ℝ] Q}
    (hc : Continuous F) (hz : F 0 = 0)
    (hom : ∀ v, 0 ≤ v → ∀ r : ℝ, 0 < r → F (r • v) = r * F v)
    (hcone : ∀ v, 0 ≤ v → cone (L v) ∧ 0 ≤ off (L v))
    (hn : ∀ v, 0 ≤ v → L v = 0 → F v ≤ 0)
    (hm : Midpoint F L) (hf : Faces F)
    (h2 : Fintype.card J ≤ 2 → ∀ v, 0 ≤ v → F v ≤ 0)
    (h3 : Removal F L) (p : J → ℝ) (hp : 0 ≤ p) : F p ≤ 0 := by
  by_contra! h
  obtain ⟨w,hw⟩ := attain hc hz hom hp h
  have hi := hw.independent hf hm (fun e => hw.pos.not_ge (hn _ hw.nn e))
  have hj := rank_three hi
  have ht : Fintype.card J = 3 := by
    by_contra e
    exact h.not_ge (h2 (by omega) p hp)
  let M := LinearEquiv.ofBijective L ⟨hi,onto_three hi ht⟩
  obtain ⟨u,hu,huw,hne,hi0,hru,he⟩ := cut_level (hw.full hf) M hcone
  have h1 := h3 ht hi u (w-u) hu.nn (sub_nonneg.mpr huw) (sub_ne_zero.mpr hne.symm)
    hi0 hru (by rw [add_sub_cancel]; exact he)
  rw [add_sub_cancel] at h1
  have hlt := total_lt huw hne
  rw [hw.norm] at hlt
  exact (h1.trans (hw.bound _ hu.nn)).not_gt (mul_lt_of_lt_one_left hw.pos hlt)

end StrongAdditivity.Columns
