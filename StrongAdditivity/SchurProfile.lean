import StrongAdditivity.PenaltyDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Scalar profiles for the square roots of the diagonal band estimates -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {l m z : ℝ}

def profile (l z : ℝ) := min (l ^ (-1/2:ℝ)) (l ^ (1/128:ℝ) * z ^ (-65/128:ℝ))

theorem profile_pos (hl : 0 < l) (hz : 0 < z) : 0 < profile l z := by
  unfold profile
  positivity

theorem profile_below (hl : 0 < l) (hz : 0 < z) (h : z ≤ l) :
    profile l z = l ^ (-1/2:ℝ) := by
  apply min_eq_left
  have hm := Real.rpow_le_rpow_of_nonpos hz h (by norm_num : (-65/128:ℝ) ≤ 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hl.le (1/128)))
  rw [← Real.rpow_add hl,show (1/128+-65/128:ℝ) = -1/2 by norm_num]

theorem profile_above (hl : 0 < l) (h : l ≤ z) :
    profile l z = l ^ (1/128:ℝ) * z ^ (-65/128:ℝ) := by
  apply min_eq_right
  have hm := Real.rpow_le_rpow_of_nonpos hl h (by norm_num : (-65/128:ℝ) ≤ 0)
  refine le_trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hl.le (1/128))) ?_
  rw [← Real.rpow_add hl,show (1/128+-65/128:ℝ) = -1/2 by norm_num]

theorem first_mass (hl : 0 < l) (hm : 0 < m) :
    IntegrableOn (fun z => profile l z * profile m z) (Ioc 0 m) ∧
    (∫ z in Ioc 0 m, profile l z * profile m z) ≤ (128/63) * (l/m) ^ (1/128:ℝ) := by
  let a := l ^ (1/128:ℝ) * m ^ (-1/2:ℝ)
  have hi : IntegrableOn (fun z : ℝ => z ^ (-65/128 : ℝ)) (Ioc 0 m) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hb (z : ℝ) (hz : z ∈ Ioc 0 m) : profile l z * profile m z ≤ a * z ^ (-65/128 : ℝ) := by
    unfold a
    rw [profile_below hm hz.1 hz.2,mul_right_comm (l ^ _) (m ^ _) _]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hm.le _)
  have hj : IntegrableOn (fun z => profile l z * profile m z) (Ioc 0 m) := by
    refine (hi.const_mul a).mono' (Measurable.aestronglyMeasurable (by unfold profile; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_of_nonneg (mul_pos (profile_pos hl hz.1) (profile_pos hm hz.1)).le]
    exact hb z hz
  refine ⟨hj,(setIntegral_mono_on hj (hi.const_mul a) measurableSet_Ioc hb).trans_eq ?_⟩
  rw [integral_const_mul,← intervalIntegral.integral_of_le hm.le,
    integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),Real.div_rpow hl.le hm.le]
  unfold a
  rw [sub_zero,mul_div_assoc',mul_assoc (l ^ _) (m ^ _),← Real.rpow_add hm,
    show (-1/2+(-65/128+1):ℝ) = -(1/128) by norm_num,Real.rpow_neg hm.le]
  ring

end StrongAdditivity.IntegralProbe
