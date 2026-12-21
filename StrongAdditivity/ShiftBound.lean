import StrongAdditivity.ScaleScore

/-! # A uniform upper bound for the quadratic remainder of the cost -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem blockCost_shift (C : CMatrix I) (r : ℝ) (Y : I → CMatrix A) :
    (blockCost (C+r • 1) Y).re = (blockCost C Y).re + r*tupleMass Y := by
  simp only [blockCost,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_ite,
    smul_zero,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Complex.add_re,Complex.re_sum,tupleMass,Complex.real_smul,
    mul_one,Complex.re_ofReal_mul,Finset.mul_sum]

namespace Regulation

variable (u : Regulation I)

omit [Fintype I] [DecidableEq I] in
theorem phiWeight_nonpos (N : ℕ) : u.phiWeight N ≤ 0 := by
  refine Finset.sum_nonpos fun k _ => ?_
  have hp := pow_nonneg u.p_pos.le k
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg u.q_pos.le k))
    (mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos hp (pow_le_one₀ u.p_pos.le u.small.le)))

omit [DecidableEq A] in
theorem shifted_le (C : CMatrix I) (c : ℝ) (N : ℕ) (Y : I → CMatrix A) :
    (blockCost (u.shifted C c N) Y).re ≤ (costSize C + |c|) * tupleMass Y := by
  have h : (blockCost C Y).re ≤ costSize C * tupleMass Y := by
    have he := costPair_bound C Y Y
    rw [mul_assoc,Real.mul_self_sqrt (tupleMass_nonneg Y)] at he
    exact (le_abs_self _).trans he
  rw [shifted,blockCost_shift,add_mul (costSize C)]
  refine add_le_add h (mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self c)) (tupleMass_nonneg Y))
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos u.pos.le
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (u.phiWeight_nonpos N)))

end Regulation
end StrongAdditivity
