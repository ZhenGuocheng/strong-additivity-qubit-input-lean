import StrongAdditivity.SourceTensor

/-! # Additivity of the mean and variance for independent blocks -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

theorem join_surprisal {x : PureVector (A × B)} {y : PureVector (C × D)}
    (s : SVDBasis (coeff x.amp)) (t : SVDBasis (coeff y.amp)) (j : s.A) (k : t.A) :
    surprisal (joinBasis s t) (j,k) = surprisal s j + surprisal t k := by
  have he : (joinBasis s t).vals (j,k) = s.vals j * t.vals k := mul_pow _ _ _
  change -Real.log ((joinBasis s t).vals (j,k)) = _
  rw [he,Real.log_mul (s.vals_pos j).ne' (t.vals_pos k).ne',neg_add]
  rfl

namespace Source

variable (u : Source ρ) (v : Source σ)

theorem expect_join (f : ℝ → ℝ) :
    (u.join v).expect f = u.expect (fun r => v.expect (fun q => f (r + q))) := by
  unfold expect
  change (∑ ij : u.I × v.I, (u.w ij.1 * v.w ij.2) *
    ∑ jk : (u.s ij.1).A × (v.s ij.2).A,
      (joinBasis (u.s ij.1) (v.s ij.2)).vals jk *
      f (surprisal (joinBasis (u.s ij.1) (v.s ij.2)) jk)) = _
  simp only [Fintype.sum_prod_type,Finset.mul_sum,join_surprisal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show (joinBasis (u.s i) (v.s l)).vals (j,k) =
    (u.s i).vals j * (v.s l).vals k from mul_pow _ _ _]
  ring

theorem mean_join : (u.join v).mean = u.mean + v.mean := by
  rw [mean,expect_join]
  have he (r : ℝ) : v.expect (fun q => id (r + q)) = r + v.mean := by
    change v.expect (fun q => r + q) = _
    rw [v.expect_add (fun _ => r) (fun q => q),v.expect_const]
    rfl
  simp_rw [he]
  rw [u.expect_add (fun r => r) (fun _ => v.mean),u.expect_const]
  rfl

theorem centered_shift (c : ℝ) :
    u.expect (fun r => (c + (r - u.mean)) ^ 2) = c ^ 2 + u.variance := by
  have he : (fun r => (c + (r - u.mean)) ^ 2) =
      (fun r => (c ^ 2 + 2 * c * (r - u.mean)) + (r - u.mean) ^ 2) := by
    funext r
    ring
  rw [he,expect_add,expect_add,expect_const,expect_scale,centered,mul_zero,add_zero]
  rfl

theorem variance_join : (u.join v).variance = u.variance + v.variance := by
  rw [variance,mean_join,expect_join]
  have he (r : ℝ) :
      v.expect (fun q => (r + q - (u.mean + v.mean)) ^ 2) =
        (r - u.mean) ^ 2 + v.variance := by
    simp_rw [show ∀ q, r + q - (u.mean + v.mean) = r - u.mean + (q - v.mean)
      from fun q => by ring]
    exact v.centered_shift _
  simp_rw [he]
  rw [expect_add,expect_const]
  rfl

end Source

end Preparation

end StrongAdditivity
