import StrongAdditivity.Branches
import QIT.States.Purification.Equivalence

/-! # Purification of a specified ensemble with vacant outcome labels -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def weighted (w : Law I) (x : I → PureVector A) (i : I) := (Real.sqrt (w i) : ℂ) • (x i).amp

omit [DecidableEq I] in
theorem weighted_state (w : Law I) (x : I → PureVector A) (i : I) :
    rankOneMatrix (weighted w x i) = w i • (x i).state.matrix := by
  ext a b
  simp only [rankOneMatrix_apply,weighted,Pi.smul_apply,smul_eq_mul,star_mul,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_apply,Complex.real_smul,
    PureVector.state_matrix_apply]
  have ht : (Real.sqrt (w i) : ℂ)^2 = (w i : ℂ) := by exact_mod_cast Real.sq_sqrt (w.nonneg i)
  linear_combination (x i).amp a * (starRingEnd ℂ) ((x i).amp b) * ht

def tagAmp (R : Type) (w : Law I) (x : I → PureVector A) (i : (I ⊕ R) × A) : ℂ :=
  Sum.elim (fun j => weighted w x j i.2) (fun _ => 0) i.1

omit [DecidableEq I] in
theorem tag_sum (R : Type) [Fintype R] (w : Law I) (x : I → PureVector A) :
    partialTraceA (rankOneMatrix (tagAmp R w x)) = (w.mix fun i => (x i).state).matrix := by
  ext a b
  rw [Law.mix_matrix,Matrix.sum_apply]
  change (∑ l : I ⊕ R, rankOneMatrix (tagAmp R w x) (l,a) (l,b)) = _
  rw [Fintype.sum_sum_type]
  simp only [rankOneMatrix_apply,tagAmp,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun M => M a b) (weighted_state w x i)

/-- Labels on the second summand have zero probability. -/
def tagged (R : Type) [Fintype R] [DecidableEq R] (w : Law I) (x : I → PureVector A) :
    PureVector ((I ⊕ R) × A) where
  amp := tagAmp R w x
  trace_rankOne_eq_one := by rw [← partialTraceA_trace,tag_sum,State.trace_eq_one]

theorem tagged_marginal (R : Type) [Fintype R] [DecidableEq R] (w : Law I)
    (x : I → PureVector A) :
    (tagged R w x).state.marginalB = w.mix fun i => (x i).state :=
  State.ext (tag_sum R w x)

theorem tagged_cost (R : Type) [Fintype R] [DecidableEq R] (w : Law I)
    (x : I → PureVector (A × B)) :
    retained (tagged R w x) = ∑ i, w i * entropy (x i).state.marginalA := by
  let z := tagged R w x
  change retained z = _
  rw [retained,Fintype.sum_sum_type]
  have hz (l : R) : outcome z (.inr l) = 0 := by
    change mass (0 : A × B → ℂ) = 0
    exact (mass_zero_iff _).mpr rfl
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have he : outcome z (.inl i) • (branch z (.inl i)).state.matrix =
      w i • (x i).state.matrix :=
    (branch_matrix z (.inl i)).trans (weighted_state w x i)
  have hu := congrArg (fun M => (Matrix.trace M).re) he
  simp only [Matrix.trace_smul,State.trace_eq_one,Complex.smul_re,
    Complex.one_re,smul_eq_mul,mul_one] at hu
  change outcome z (.inl i) * _ = _
  rw [hu] at he ⊢
  by_cases hi : w i = 0
  · simp [hi]
  have hv : (branch z (.inl i)).state = (x i).state :=
    State.ext (smul_right_injective _ hi he)
  rw [hv]

end Preparation

end StrongAdditivity
