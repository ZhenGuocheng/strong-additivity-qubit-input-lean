import StrongAdditivity.Stationary

/-! # A bound on the shifted cost independent of the cutoff -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (u : Regulation I)

omit [Fintype I] [DecidableEq I] in
theorem phiWeight_abs (N : ℕ) : |u.phiWeight N| ≤ 2 * (1-u.ratio)⁻¹ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (geom_bound u.ratio_pos.le u.ratio_small N)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [phiWeight,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  have hp := pow_pos u.p_pos k
  have hl := pow_le_one₀ u.p_pos.le u.small.le (n := k)
  have hq := pow_pos u.q_pos k
  rw [abs_mul,abs_of_pos (inv_pos.mpr hq),phi,
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hl))]
  have he : -(u.p^k * Real.log (u.p^k)) ≤ 2 * √(u.p^k) := by
    linarith only [log_budget hp hl,
      mul_nonneg hp.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))]
  apply (mul_le_mul_of_nonneg_left he (inv_pos.mpr hq).le).trans_eq
  have hs : √(u.p^k) = √u.p ^ k := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg u.p) k),
      ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt u.p_pos.le]
  rw [ratio,div_pow,hs,div_eq_inv_mul]
  ring

def costLimit (C : CMatrix I) (b : ℝ) :=
  costSize C + (|b| + u.ε * (2 * (2 * (1-u.ratio)⁻¹))) * costSize (1 : CMatrix I)

theorem shifted_size (C : CMatrix I) (b : ℝ) (N : ℕ) :
    costSize (u.shifted C b N) ≤ u.costLimit C b := by
  let d := b + u.ε * (2 * u.phiWeight N)
  have he : |d| ≤ |b| + u.ε * (2 * (2 * (1-u.ratio)⁻¹)) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos u.pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (u.phiWeight_abs N) (by norm_num)) u.pos.le)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (costSize_nonneg (1 : CMatrix I))))
  change costSize (C + d • 1) ≤ costSize C + |d| * costSize (1 : CMatrix I)
  simp only [costSize,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.add_apply,Matrix.smul_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (C i j) (d • (1 : CMatrix I) i j)

end StrongAdditivity.Regulation
