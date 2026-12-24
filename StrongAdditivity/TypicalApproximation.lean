import StrongAdditivity.TruncatedVector
import StrongAdditivity.TraceMixtures
import StrongAdditivity.ExactPreparation

/-! # Finite-block dilution from the variance of the source -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

theorem Source.approximation (u : Source ρ) {T : ℝ} (ht : u.mean < T)
    (d : ℕ) (hd : Real.exp T ≤ d) :
    ∃ τ : State (A × B), SchmidtNumberLE τ d ∧
      (T - u.mean)^2 * (τ.normalizedTraceDistance ρ)^2 ≤ u.variance := by
  choose y hy he using fun i => truncate (u.s i) T d hd
  let τ := u.w.mix (fun i => (y i).state)
  refine ⟨τ,⟨u.I,inferInstance,u.w,y,rfl,fun i _ => hy i⟩,?_⟩
  have hm := mixture_sq u.w (fun i => (y i).state) (fun i => (u.x i).state)
  rw [u.mix] at hm
  have hw := hm.trans (u.w.mean_mono fun i _ => he i)
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg (T - u.mean))).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (discard_chebyshev (u.s i) ht) (u.w.nonneg i)

theorem Source.prepares {n m : ℕ} (u : Source (ρ.tensorPowerBipartite n))
    {T ε : ℝ} (ht : u.mean < T) (he : 0 < ε)
    (hd : T ≤ m * Real.log 2) (hv : u.variance < (T - u.mean)^2 * ε^2) :
    Prepares ρ n m ε := by
  have hx : Real.exp T ≤ ((2 ^ m : ℕ) : ℝ) := by
    rw [← Real.le_log_iff_exp_le (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact hd
  obtain ⟨τ,hr,hu⟩ := u.approximation ht _ hx
  refine ⟨τ,prepare_mixed _ hr,?_⟩
  by_contra! h
  exact hv.not_ge (le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h _) (sq_nonneg _)) hu)

end Preparation

end StrongAdditivity
