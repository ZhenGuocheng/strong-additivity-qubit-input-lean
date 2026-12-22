import StrongAdditivity.PenaltyDensity
import StrongAdditivity.RepairLift

/-! # Integrability and explicit truncation bounds for each ordered pair -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {p t : ℝ}

theorem measurable_density : Measurable density :=
  measurable_id.pow_const _

theorem phi_root {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : |phi t| ≤ 2 * √t := by
  rw [phi,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos ht.le ht'))]
  linarith only [log_budget ht ht',
    mul_nonneg ht.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]

theorem dominated_root {c l : ℝ} {f : ℝ → ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 l)))
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ c * √t) :
    IntegrableOn (fun t => density t * f t) (Ioc 0 l) ∧
      |∫ t in Ioc 0 l, density t * f t| ≤ c * (∫ t in Ioc 0 l, density t * √t) := by
  have hh (t : ℝ) (ht : t ∈ Ioc 0 l) : |density t * f t| ≤ c * (density t * √t) := by
    rw [abs_mul,abs_of_pos (density_pos ht.1),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h t ⟨ht.1,ht.2.trans hl'⟩) (density_pos ht.1).le
  have hg := (root_integrable hl).const_mul c
  have hi : IntegrableOn (fun t => density t * f t) (Ioc 0 l) := by
    apply hg.mono' (measurable_density.aestronglyMeasurable.mul hf)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Pi.mul_apply,Real.norm_eq_abs] using hh t ht
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi.abs hg measurableSet_Ioc hh

def correction (p : ℝ) := ∫ t in Ioc (cutoff p) 1, density t * phi t

theorem phi_integrable : IntegrableOn (fun t => density t * phi t) (Ioc 0 1) :=
  (dominated_root zero_le_one le_rfl (show Continuous phi from Real.continuous_mul_log).aestronglyMeasurable
    (fun _ ht => phi_root ht.1 ht.2)).1

theorem correction_bound (hp : 0 < p) : |correction p| ≤ 2 * (64/31) := by
  have hl := cutoff_pos hp
  have hb := root_mass (p := 1) zero_lt_one
  simp only [cutoff,one_pow,mul_one] at hb
  rw [← hb,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (setIntegral_mono_set
    ((root_integrable zero_le_one).const_mul 2) ?_
    (show Ioc (cutoff p) 1 ⊆ Ioc (0:ℝ) 1 from Ioc_subset_Ioc_left hl.le).eventuallyLE)
  · apply setIntegral_mono_on
      (phi_integrable.mono_set (Ioc_subset_Ioc_left hl.le)).abs
      (((root_integrable zero_le_one).mono_set (Ioc_subset_Ioc_left hl.le)).const_mul 2)
      measurableSet_Ioc
    intro t ht
    have ht' := hl.trans ht.1
    rw [abs_mul,abs_of_pos (density_pos ht'),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (phi_root ht' ht.2) (density_pos ht').le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by norm_num) (mul_nonneg (density_pos ht.1).le (Real.sqrt_nonneg _))

end StrongAdditivity.IntegralProbe
