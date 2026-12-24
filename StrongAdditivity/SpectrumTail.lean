import StrongAdditivity.SchmidtSource

/-! # A cutoff for the Schmidt coefficients and its discarded probability -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {z : PureVector (A × B)} (s : SVDBasis (coeff z.amp))

/-- Drop Schmidt weights with surprisal above the threshold. -/
def light (T : ℝ) (i : s.A) : ℝ :=
  if T < surprisal s i then s.vals i else 0

def keep (T : ℝ) (i : s.A) : ℝ :=
  if T < surprisal s i then 0 else s.d i

def discarded (T : ℝ) := ∑ i, light s T i

theorem keep_sum (T : ℝ) :
    ∑ i, (keep s T i)^2 = 1 - discarded s T := by
  rw [← vals_sum s,discarded,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : T < surprisal s i
  · simp [keep,light,h]
  simp only [keep,light,ite_eq_right h,sub_zero]
  rfl

theorem discarded_nonneg (T : ℝ) : 0 ≤ discarded s T := by
  apply Finset.sum_nonneg
  intro i _
  unfold light
  exact ite_nonneg (s.vals_pos i).le le_rfl

theorem discard_chebyshev {μ T : ℝ} (h : μ < T) :
    (T - μ)^2 * discarded s T ≤
      ∑ i, s.vals i * (surprisal s i - μ)^2 := by
  rw [discarded,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs := (s.vals_pos i).le
  rw [light]
  split
  · next hi =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h.le)
        (by linarith) 2) hs
  rw [mul_zero]
  exact mul_nonneg hs (sq_nonneg _)

theorem keep_dimension (T : ℝ) :
    ((realDiag (keep s T)).rank : ℝ) ≤ Real.exp T := by
  let K := Finset.univ.filter fun i => keep s T i ≠ 0
  have hr : (realDiag (keep s T)).rank = K.card := by
    rw [realDiag,Matrix.rank_diagonal]
    rw [Fintype.card_subtype]
    simp only [Complex.ofReal_eq_zero,ne_eq,K]
  have he : (K.card : ℝ) * Real.exp (-T) ≤ 1 := by
    calc
      _ = ∑ _i ∈ K, Real.exp (-T) := by simp
      _ ≤ ∑ i ∈ K, s.vals i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hk := (Finset.mem_filter.mp hi).2
        have hh : surprisal s i ≤ T := le_of_not_gt fun h => hk (ite_eq_left h)
        rw [← Real.le_log_iff_exp_le (s.vals_pos i)]
        unfold surprisal at hh
        linarith
      _ ≤ ∑ i, s.vals i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ => (s.vals_pos j).le)
      _ = 1 := vals_sum s
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at he
  rwa [hr]

end Preparation

end StrongAdditivity
