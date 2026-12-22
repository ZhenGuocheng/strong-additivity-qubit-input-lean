import StrongAdditivity.QutritMarginals
import StrongAdditivity.FullTraceNorm
import QIT.States.TraceNorm.Variational

/-! # Exact full trace norms between the environment outputs -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

open Polynomial Reflection

theorem three_roots (M : CMatrix Tri) (a b c : ℂ)
    (he : ∀ z : ℂ, (Matrix.scalar Tri z - M).det = (z-a)*(z-b)*(z-c)) :
    M.charpoly.roots = ({a,b,c} : Multiset ℂ) := by
  let s := ({a,b,c} : Multiset ℂ)
  have hf : M.charpoly = (s.map (fun x => X - C x)).prod := by
    apply Polynomial.funext
    intro z
    rw [eval_charpoly,he]
    simp [s,mul_assoc]
  rw [hf,roots_multiset_prod_X_sub_C]

theorem first_environment_spectrum :
    (rightFirst 1).charpoly.roots =
      ({0, (((3 + Real.sqrt 5)/6 : ℝ) : ℂ), (((3 - Real.sqrt 5)/6 : ℝ) : ℂ)} : Multiset ℂ) := by
  apply three_roots
  intro z
  have hs : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [Matrix.det_fin_three,Matrix.scalar_apply,Matrix.diagonal_apply,rightFirst]
  linear_combination z / 36 * hs

theorem sqrt_five_gt_two : 2 < Real.sqrt 5 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]

theorem first_distance :
    traceNorm (((complement first).outputChannel.applyState (basisKet 1).state).matrix -
        ((complement first).outputChannel.applyState (basisKet 0).state).matrix) =
      (1 + Real.sqrt 5) / 3 := by
  have hh : (rightFirst 1).IsHermitian := by
    rw [← first_right]
    exact State.pos _ |>.isHermitian
  rw [column_environment,column_environment,first_right,first_right]
  have he : rightFirst 0 = (((1/3 : ℝ) : ℂ)) • (1 : CMatrix Tri) := by norm_num [rightFirst]
  rw [he,traceNorm_shift hh,spectralSum,first_environment_spectrum]
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
    Multiset.sum_cons,Multiset.sum_singleton,Complex.zero_re,Complex.ofReal_re]
  rw [abs_of_nonpos (show (0:ℝ) - 1/3 ≤ 0 by norm_num),
    abs_of_pos (show 0 < (3 + Real.sqrt 5)/6 - 1/3 by linarith [sqrt_five_gt_two]),
    abs_of_neg (show (3 - Real.sqrt 5)/6 - 1/3 < 0 by linarith [sqrt_five_gt_two])]
  ring

theorem second_distance :
    traceNorm (((complement second).outputChannel.applyState (basisKet 1).state).matrix -
        ((complement second).outputChannel.applyState (basisKet 2).state).matrix) = 9/5 := by
  rw [column_environment,column_environment,second_right,second_right,traceNorm_sub_diag]
  norm_num [rightSecond,Tri,Fin.sum_univ_succ]

end StrongAdditivity.Qutrit
