import StrongAdditivity.WeightBoundary
import StrongAdditivity.BlochPlane

/-! # Independence of the visible qubit columns at a positive interior maximum -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch
variable {J : Type} [Fintype J]

def Midpoint (F : (J → ℝ) → ℝ) (L : (J → ℝ) →ₗ[ℝ] Q) : Prop :=
  ∀ w v, 0 ≤ w-v → 0 ≤ w+v → L v = 0 → 2 * F w ≤ F (w-v) + F (w+v)

variable {w : J → ℝ} {F : (J → ℝ) → ℝ}

theorem Peak.independent {L : (J → ℝ) →ₗ[ℝ] Q}
    (h : Peak F w) (hf : Faces F) (hm : Midpoint F L) (hn : L w ≠ 0) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).mpr ?_
  intro v hv
  by_contra he
  obtain ⟨r,ha,hb,ht⟩ := (h.full hf).split he
  have hr : L (r • v) = 0 := by rw [map_smul,hv,smul_zero]
  have hu : w-r • v ≠ 0 := by
    intro hz
    apply hn
    rw [sub_eq_zero.mp hz,hr]
  have hx := mul_pos (total_pos ha hu) h.pos
  have hy : total (w-r • v) + total (w+r • v) = 2 := by
    simp only [total,Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have he' : ∑ i, w i = 1 := h.norm
    linarith
  have hz := congrArg (· * F w) hy
  linarith only [hm _ _ ha hb hr,hf _ ha ht,h.bound _ hb,hx,hz]

theorem rank_three {L : (J → ℝ) →ₗ[ℝ] Q} (hi : Function.Injective L) :
    Fintype.card J ≤ 3 := by
  have he := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Q,Module.finrank_prod] using he

theorem onto_three {L : (J → ℝ) →ₗ[ℝ] Q} (hi : Function.Injective L)
    (hc : Fintype.card J = 3) : Function.Surjective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
  simp [Q,Module.finrank_prod,hc]

end StrongAdditivity.Columns
