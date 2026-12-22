import StrongAdditivity.GramControl

/-! # Relative bounds and reciprocals of the probe weights on a compact window -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind} {p D : ℝ}

theorem gain_balance (c : ℝ) : gain c false ^ 2 = Real.exp c * gain c true ^ 2 := by
  have hh := (div_eq_iff (gain_pos c true).ne').mp (gain_ratio c)
  rw [hh,mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]

theorem gain_compare (hc : |c| ≤ D) (b : Bool) :
    gain c (!b) ^ 2 ≤ Real.exp D * gain c b ^ 2 := by
  cases b
  · have hh : gain c true ^ 2 = Real.exp (-c) * gain c false ^ 2 := by
      rw [gain_balance,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    rw [Bool.not_false,hh]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((neg_le_abs c).trans hc)) (sq_nonneg _)
  · rw [Bool.not_true,gain_balance]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self c).trans hc)) (sq_nonneg _)

theorem gain_lower (hc : |c| ≤ D) (b : Bool) : 1 ≤ 2 * Real.exp D * gain c b := by
  have he : 1 ≤ Real.exp D := Real.one_le_exp ((abs_nonneg c).trans hc)
  have hh : gain c b ^ 2 + gain c (!b) ^ 2 = 1 := by
    cases b
    · exact gain_sq c
    · rw [add_comm]; exact gain_sq c
  have hl : gain c b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (gain c (!b))]
  have hb : gain c b ^ 2 ≤ gain c b := by nlinarith [gain_pos c b]
  nlinarith only [hh,gain_compare hc b,mul_le_mul_of_nonneg_right he (sq_nonneg (gain c b)),
    mul_le_mul_of_nonneg_left hb (Real.exp_pos D).le]

theorem window_control (hp : 0 < p) (hp' : p ≤ 1) (hc : |c| ≤ D)
    (hr : m = .row → p • rowG Y k ≤ rowG Y i) :
    Controlled m Y i k c (Real.exp D * p⁻¹) := by
  have he : 1 ≤ Real.exp D := Real.one_le_exp ((abs_nonneg c).trans hc)
  refine ⟨one_le_mul_of_one_le_of_one_le he (one_le_inv₀ hp |>.mpr hp'),?_⟩
  intro h
  have hg : rowG Y k ≤ p⁻¹ • rowG Y i := by
    simpa only [smul_smul,inv_mul_cancel₀ hp.ne',one_smul] using
      smul_le_smul_of_nonneg_left (hr h) (inv_nonneg.mpr hp.le)
  change gain c true^2 • rowG Y k ≤ _ • gain c false^2 • rowG Y i
  apply (smul_le_smul_of_nonneg_left hg (sq_nonneg (gain c true))).trans
  rw [smul_smul,smul_smul,mul_right_comm (Real.exp D)]
  exact smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gain_compare hc false) (inv_nonneg.mpr hp.le)) (rowG_pos _ _)

end StrongAdditivity.IntegralProbe
