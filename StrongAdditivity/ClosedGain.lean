import StrongAdditivity.InteriorGain

/-! # Extension by continuity to the entire closed orthant -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def interiorize (p : Slot → ℝ) (t : ℝ) := fun i => p i + t

theorem interiorize_pos {p : Slot → ℝ} (hp : 0 ≤ p) {t : ℝ} (ht : 0 < t) (i : Slot) :
    0 < interiorize p t i := add_pos_of_nonneg_of_pos (hp i) ht

theorem continuous_interiorize (p : Slot → ℝ) : Continuous (interiorize p) := by
  unfold interiorize
  fun_prop

@[simp] theorem interiorize_zero (p : Slot → ℝ) : interiorize p 0 = p := by
  ext i
  simp [interiorize]

theorem closed_regularized {ε : ℝ} (hε : 0 ≤ ε) :
    ConcaveOn ℝ (Ici (0 : Slot → ℝ)) (gainAt ε) := by
  refine ⟨convex_Ici _,?_⟩
  intro p hp q hq a b ha hb hab
  have hl := (continuous_gainAt (continuous_const (y := ε)) (continuous_interiorize p)).const_smul a
  have hr := (continuous_gainAt (continuous_const (y := ε)) (continuous_interiorize q)).const_smul b
  have hu := continuous_gainAt (continuous_const (y := ε))
    (((continuous_interiorize p).const_smul a).add ((continuous_interiorize q).const_smul b))
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), a • gainAt ε (interiorize p t) + b • gainAt ε (interiorize q t)
      ≤ gainAt ε (a • interiorize p t + b • interiorize q t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h₁ := interiorize_pos hp (mem_Ioi.mp ht)
    have h₂ := interiorize_pos hq (mem_Ioi.mp ht)
    rcases hε.eq_or_lt with he | he
    · rw [← he]
      exact interior_concave h₁ h₂ ha hb hab
    exact interior_regularized h₁ h₂ he ha hb hab
  simpa only [Pi.add_apply,Pi.smul_apply,interiorize_zero] using
    le_of_tendsto_of_tendsto (hl.add hr).continuousWithinAt hu.continuousWithinAt hm

/-- Property (2) in the six-block proof. -/
theorem closed_concave : ConcaveOn ℝ (Ici (0 : Slot → ℝ)) (gainAt 0) :=
  closed_regularized le_rfl

end Six

end StrongAdditivity
