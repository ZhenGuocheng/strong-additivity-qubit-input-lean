import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import StrongAdditivity.PenaltyDensity

/-! # Integrating the almost-everywhere inequality for the positive trace -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

def integratingFactor (b x : ℝ) := Real.exp (4/b * x ^ (1/64:ℝ))

variable {x b R : ℝ}

theorem factor_deriv (hb : 0 < b) (hx : 0 < x) :
    deriv (integratingFactor b) x =
      integratingFactor b x * (x ^ (1/64:ℝ) / (16*b*x)) := by
  have hh := ((Real.hasDerivAt_rpow_const (p := 1/64) (Or.inl hx.ne')).const_mul (4/b)).exp
  unfold integratingFactor
  rw [hh.deriv,Real.rpow_sub hx,Real.rpow_one]
  field_simp
  ring

theorem integrate_slope (hb : 0 < b) (hr : 2 ≤ R) {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 2 R)
    (hs : ∀ x, 2 ≤ x → x ≤ R → DifferentiableAt ℝ f x →
      x ^ (1/64:ℝ) * f x ≤ 16*b * (-x * deriv f x)) :
    integratingFactor b R * f R ≤ integratingFactor b 2 * f 2 := by
  have ha : AbsolutelyContinuousOnInterval (integratingFactor b) 2 R := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    unfold integratingFactor
    refine (contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne ?_)).exp
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact (show (0:ℝ) < t from lt_of_lt_of_le (by norm_num) ht.1).ne'
  rw [← sub_nonpos,← ha.integral_deriv_mul_eq_sub hf,intervalIntegral.integral_of_le hr]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hf.ae_differentiableAt] with t ht hd
  have ht' : 0 < t := lt_trans (by norm_num) ht.1
  have hh := hs t ht.1.le ht.2 (hd (by rw [uIcc_of_le hr]; exact ⟨ht.1.le,ht.2⟩))
  have h : (t ^ (1/64:ℝ) / (16*b*t)) * f t + deriv f t ≤ 0 := by
    rw [div_mul_eq_mul_div,← le_neg_iff_add_nonpos_right,div_le_iff₀ (by positivity)]
    linarith
  rw [factor_deriv hb ht',mul_assoc,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h

end StrongAdditivity.IntegralProbe
