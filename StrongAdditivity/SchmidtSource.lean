import StrongAdditivity.TrialZero
import StrongAdditivity.Powers

/-! # Mean and variance of the Schmidt surprisal in an ensemble -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- A pure-state ensemble together with a compact singular decomposition
of each coefficient matrix. All probabilities within each spectrum are positive. -/
structure Source (ρ : State (A × B)) where
  I : Type
  [finite : Fintype I]
  w : Law I
  x : I → PureVector (A × B)
  mix : w.mix (fun i => (x i).state) = ρ
  s : ∀ i, SVDBasis (coeff (x i).amp)

attribute [instance] Source.finite

theorem vals_sum {z : PureVector (A × B)} (s : SVDBasis (coeff z.amp)) :
    ∑ j, s.vals j = 1 := by
  rw [← s.trace_vals,hsSq,← pure_left,State.trace_eq_one,Complex.one_re]

def surprisal {z : PureVector (A × B)} (s : SVDBasis (coeff z.amp)) (j : s.A) : ℝ :=
  -Real.log (s.vals j)

namespace Source
variable {ρ : State (A × B)} (u : Source ρ)

def expect (f : ℝ → ℝ) : ℝ :=
  ∑ i, u.w i * ∑ j, (u.s i).vals j * f (surprisal (u.s i) j)

def mean : ℝ := u.expect id

def variance : ℝ := u.expect fun r => (r - u.mean)^2

theorem variance_nonneg : 0 ≤ u.variance :=
  Finset.sum_nonneg fun i _ => mul_nonneg (u.w.nonneg i)
    (Finset.sum_nonneg fun j _ => mul_nonneg ((u.s i).vals_pos j).le (sq_nonneg _))

theorem mean_eq : u.mean = ∑ i, u.w i * entropy (u.x i).state.marginalA := by
  refine Finset.sum_congr rfl fun i _ => congrArg (u.w i * ·) ?_
  have h := (u.s i).entropy
  rw [G_unit,ent] at h
  rw [← neg_neg (entropy _),h,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [id,surprisal,mul_neg]
  rfl

theorem optimum (ρ : State (A × B)) : ∃ u : Source ρ, u.mean = EF ρ := by
  obtain ⟨I,inst,w,x,_,hm,he⟩ := EF_attained ρ
  let u : Source ρ := ⟨I,w,x,hm,fun i => Classical.choice (svd_exists _)⟩
  exact ⟨u,u.mean_eq.trans he⟩

theorem expect_const (c : ℝ) : u.expect (fun _ => c) = c := by
  simp only [expect,← Finset.sum_mul,vals_sum,Law.sum,one_mul]

theorem expect_add (f g : ℝ → ℝ) :
    u.expect (fun r => f r + g r) = u.expect f + u.expect g := by
  simp only [expect,mul_add,Finset.sum_add_distrib]

theorem expect_scale (c : ℝ) (f : ℝ → ℝ) :
    u.expect (fun r => c * f r) = c * u.expect f := by
  simp only [expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem centered : u.expect (fun r => r - u.mean) = 0 := by
  simp only [expect, mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,vals_sum,
    Law.sum,one_mul]
  exact sub_self u.mean

end Source

end Preparation

end StrongAdditivity
