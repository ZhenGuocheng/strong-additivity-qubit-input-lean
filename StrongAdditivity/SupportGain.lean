import StrongAdditivity.ClosedGain
import StrongAdditivity.GainScaling
import StrongAdditivity.SupportingCone

/-! # A linear supporting cost at any strictly positive six-tuple -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

/-- Superadditivity follows by evaluating concavity at the midpoint. -/
theorem gain_add {p q : Slot → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gainAt 0 p + gainAt 0 q ≤ gainAt 0 (p+q) := by
  have h : 0 ≤ (1/2:ℝ) := by norm_num
  have hc := closed_concave.2 (mem_Ici.mpr hp) (mem_Ici.mpr hq) h h (by norm_num)
  rw [← smul_add _ p q, gain_homogeneous h (add_nonneg hp hq),smul_eq_mul,smul_eq_mul] at hc
  linarith only [hc]

def gainEpigraph : PointedCone ℝ ((Slot → ℝ) × ℝ) where
  carrier := {v | 0 ≤ v.1 ∧ -gainAt 0 v.1 ≤ v.2}
  zero_mem' := by
    have hz : gainAt 0 (0 : Slot → ℝ) = 0 := by
      simpa using gain_homogeneous (a := 0) le_rfl (p := 0) le_rfl
    exact ⟨le_rfl,by change -gainAt 0 (0 : Slot → ℝ) ≤ 0; rw [hz,neg_zero]⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ ⟨p,a⟩ ⟨hp,ha⟩
    change 0 ≤ p at hp
    change -gainAt 0 p ≤ a at ha
    refine ⟨smul_nonneg hr hp,?_⟩
    change -gainAt 0 (r • p) ≤ r*a
    rw [gain_homogeneous hr hp,← mul_neg]
    exact mul_le_mul_of_nonneg_left ha hr
  add_mem' := by
    rintro ⟨p,a⟩ ⟨q,b⟩ ⟨hp,ha⟩ ⟨hq,hb⟩
    change 0 ≤ p at hp
    change 0 ≤ q at hq
    change -gainAt 0 p ≤ a at ha
    change -gainAt 0 q ≤ b at hb
    refine ⟨add_nonneg hp hq,?_⟩
    change -gainAt 0 (p+q) ≤ a+b
    linarith only [ha,hb,gain_add hp hq]

theorem support_gain {p : Slot → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ L : (Slot → ℝ) →ₗ[ℝ] ℝ, L p = gainAt 0 p ∧ ∀ q, 0 ≤ q → gainAt 0 q ≤ L q := by
  let i : Slot := (0,false)
  let l : (Slot → ℝ) →ₗ[ℝ] ℝ := (p i)⁻¹ • LinearMap.proj i
  have hl : l p = 1 := inv_mul_cancel₀ (hp i).ne'
  have h₁ (t a : ℝ) (ht : (t • p,a) ∈ gainEpigraph) : t * -gainAt 0 p ≤ a := by
    have h0 : 0 ≤ t * p i := ht.1 i
    have hn : 0 ≤ t := nonneg_of_mul_nonneg_left h0 (hp i)
    have h : -gainAt 0 (t • p) ≤ a := ht.2
    rwa [gain_homogeneous hn (fun j => (hp j).le),← mul_neg] at h
  have h₂ (y : Slot → ℝ) : ∃ t a : ℝ, (t • p + y,a) ∈ gainEpigraph := by
    obtain ⟨t,ht⟩ := Set.finite_range (fun j => -y j / p j) |>.bddAbove
    refine ⟨t, -gainAt 0 (t • p + y),?_,le_rfl⟩
    intro j
    have hh := (div_le_iff₀ (hp j)).mp (ht (mem_range_self j))
    change 0 ≤ t*p j + y j
    linarith only [hh]
  obtain ⟨L,hL,hq⟩ := support_cone gainEpigraph p (-gainAt 0 p) l hl h₁ h₂
  refine ⟨-L,by simp only [LinearMap.neg_apply,hL,neg_neg],fun q h => ?_⟩
  exact le_neg.mpr (hq q _ ⟨h,le_rfl⟩)

end Six

end StrongAdditivity
