import StrongAdditivity.FormationContinuity
import StrongAdditivity.Powers

/-! # Regularization and uniform control of the error per output copy -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open Filter Topology
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem cost_nonneg (ρ : State (A × B)) : 0 ≤ EC ρ :=
  ge_of_tendsto (EC_limit ρ) (Eventually.of_forall fun _ =>
    div_nonneg (EF_nonneg _) (Nat.cast_nonneg _))

theorem per_copy (ρ : State (A × B)) {n : ℕ} (hn : 0 < n) :
    EC ρ ≤ EF (ρ.tensorPowerBipartite n) / n := by
  apply (blockEF_subadditive ρ).lim_le_div _ hn.ne'
  refine ⟨0,?_⟩
  rintro _ ⟨j,rfl⟩
  exact div_nonneg (EF_nonneg _) (Nat.cast_nonneg _)

theorem penalty_power (a : ℕ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    penalty (a ^ n) t ≤ n * penalty a t := by
  rw [penalty,penalty,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos one_lt_two).le
  have ha : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := mul_nonneg (by linarith : 0 ≤ 1 + t)
    (binaryEntropy_afw_argument_nonneg ht)
  simp only [afwContinuityModulus,log2,Nat.cast_pow,Real.log_pow,div_eq_mul_inv] at hb ⊢
  linarith only [le_mul_of_one_le_left hb ha]

theorem small_penalty (a : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t > 0, penalty a t < ε := by
  have h : Tendsto (fun t => afwContinuityModulus a t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_afwContinuityModulus_nhdsWithin_zero_right a).mul_const (Real.log 2)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (h.eventually (gt_mem_nhds he))).exists

end Preparation

end StrongAdditivity
