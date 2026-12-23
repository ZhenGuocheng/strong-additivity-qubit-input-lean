import StrongAdditivity.PenaltyDensity
import StrongAdditivity.MixBounds

/-! # A tail bound at the cutoff used for two-copy variations -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {p t : ℝ}

def fineWeight (t : ℝ) := t ^ (15/16:ℝ)

theorem fine_pos (ht : 0 < t) : 0 < fineWeight t := Real.rpow_pos_of_pos ht _

theorem le_fine (ht : 0 < t) (ht' : t ≤ 1) : t ≤ fineWeight t := by
  have he := Real.rpow_le_rpow_of_exponent_ge ht ht' (show (15/16:ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at he

theorem log_tail (ht : 0 < t) : -(t * Real.log t) ≤ 16 * fineWeight t := by
  have hp : 0 < t ^ (-1/16:ℝ) := Real.rpow_pos_of_pos ht _
  have he := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow ht] at he
  have hf : fineWeight t = t * t ^ (-1/16:ℝ) := by
    unfold fineWeight
    conv_rhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    norm_num
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_left he ht.le,ht]

theorem density_fine (ht : 0 < t) :
    density t * fineWeight t = t ^ (-5/64:ℝ) := by
  rw [density,fineWeight,← Real.rpow_add ht]
  norm_num

theorem fine_integrable {l : ℝ} (hl : 0 ≤ l) :
    IntegrableOn (fun t => density t * fineWeight t) (Ioc 0 l) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-5/64:ℝ)) (Ioc 0 l) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hi.congr_fun (fun _ ht => (density_fine ht.1).symm) measurableSet_Ioc

theorem fine_mass (hp : 0 < p) :
    (∫ t in Ioc 0 (cutoff p), density t * fineWeight t) = 64/59 * p^118 := by
  have hl := (cutoff_pos hp).le
  rw [setIntegral_congr_fun measurableSet_Ioc
    (show EqOn (fun t => density t * fineWeight t) (fun t : ℝ => t ^ (-5/64:ℝ)) (Ioc 0 (cutoff p))
      from fun _ ht => density_fine ht.1),← intervalIntegral.integral_of_le hl,
    integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),cutoff,
    ← Real.rpow_natCast_mul hp.le,show (128:ℕ) * ((-5/64 : ℝ)+1) = ((118:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  ring

theorem fine_cutoff (hp : 0 < p) : fineWeight (cutoff p) = p^120 := by
  rw [fineWeight,cutoff,← Real.rpow_natCast_mul hp.le,
    show (128:ℕ)*(15/16:ℝ) = ((120:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end StrongAdditivity.IntegralProbe
