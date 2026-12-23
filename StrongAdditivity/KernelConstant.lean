import StrongAdditivity.KernelIntegral
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The constant term in the integral of the two-copy kernel -/

noncomputable section
namespace StrongAdditivity

open Real MeasureTheory Set

def tailTerm (n : ℕ) (x : ℝ) := x * Real.exp (-(((n+1:ℕ) : ℝ)*x))

theorem integral_tailTerm (n : ℕ) :
    ∫ x in Ioi (0:ℝ), tailTerm n x = 1/((n+1:ℕ) : ℝ)^2 := by
  have hg : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by norm_num : (0:ℝ) < 2) (by positivity : (0:ℝ) < ((n+1:ℕ) : ℝ))
  simpa only [show (2:ℝ)-1 = 1 by norm_num,rpow_one,rpow_two,div_pow,one_pow,hg,mul_one,
    tailTerm] using he

theorem tailTerm_series {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => tailTerm n x) (kernelTail x) := by
  have hp := Real.exp_pos (-x)
  have hn := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hs := (hasSum_geometric_of_lt_one hp.le hn).mul_left (x * Real.exp (-x))
  have he (n : ℕ) : x * Real.exp (-x) * Real.exp (-x)^n = tailTerm n x := by
    rw [tailTerm,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
    push_cast
    ring_nf
  simp_rw [he] at hs
  have h : x * Real.exp (-x) * (1-Real.exp (-x))⁻¹ = kernelTail x := by
    rw [kernelTail,abs_of_pos hx,exp_slope _ hx.ne',inv_div,Real.exp_neg]
    have hh := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
    have hh' := sub_ne_zero.mpr hn.ne'
    rw [Real.exp_neg] at hh'
    field_simp
  rwa [h] at hs

theorem integral_kernelTail_half :
    ∫ x in Ioi (0:ℝ), kernelTail x = Real.pi^2/6 := by
  have hs : HasSum (fun n : ℕ => 1 / ((n+1:ℕ) : ℝ)^2) (Real.pi^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hi (n : ℕ) : Integrable (tailTerm n) (volume.restrict (Ioi (0:ℝ))) := by
    by_contra h
    have he := integral_undef h
    rw [integral_tailTerm] at he
    exact (by positivity : 0 < 1 / ((n+1:ℕ) : ℝ)^2).ne' he
  have hm : Summable fun n : ℕ => ∫ x in Ioi (0:ℝ), ‖tailTerm n x‖ := by
    refine hs.summable.congr ?_
    intro n
    rw [← integral_tailTerm n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (Real.norm_of_nonneg (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)).symm
  calc
    _ = ∫ x in Ioi (0:ℝ), ∑' n : ℕ, tailTerm n x :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ hx => (tailTerm_series hx).tsum_eq.symm)
    _ = ∑' n : ℕ, ∫ x in Ioi (0:ℝ), tailTerm n x :=
        (integral_tsum_of_summable_integral_norm hi hm).symm
    _ = _ := by simp_rw [integral_tailTerm]; exact hs.tsum_eq

end StrongAdditivity
