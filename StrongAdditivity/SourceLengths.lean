import StrongAdditivity.SourceEquiv
import StrongAdditivity.SourceMoments
import StrongAdditivity.PenaltyLimit

/-! # Uniform moment bounds at every output length -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open Filter Topology
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Select a fixed efficient block using the regularized limit. -/
theorem efficient_block (ρ : State (A × B)) {a : ℝ} (ha : EC ρ < a) :
    ∃ k : ℕ, 0 < k ∧ ∃ u : Source (ρ.tensorPowerBipartite k), u.mean ≤ k * a := by
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((EC_limit ρ).eventually (gt_mem_nhds ha))).exists
  obtain ⟨u,hu⟩ := Source.optimum (ρ.tensorPowerBipartite k)
  refine ⟨k,hk,u,?_⟩
  rw [hu,mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < (k : ℝ))).mp he).le

/-- The finitely many remainders require only constant overhead. -/
theorem source_bounds (ρ : State (A × B)) {a : ℝ} (ha : EC ρ < a) :
    ∃ b c : ℝ, ∀ n : ℕ, ∃ u : Source (ρ.tensorPowerBipartite n),
      u.mean ≤ n * a + b ∧ u.variance ≤ n * c + b := by
  obtain ⟨k,hk,v,hv⟩ := efficient_block ρ ha
  choose x _hx using fun n => Source.optimum (ρ.tensorPowerBipartite n)
  obtain ⟨b,hb⟩ := ((Set.finite_Iio k).image
    (fun n => max ((x n).mean) ((x n).variance))).bddAbove
  have hc := v.variance_nonneg
  have ha' := (cost_nonneg ρ).trans ha.le
  refine ⟨b,v.variance,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnk : n < k
    · have hm : max (x n).mean (x n).variance ≤ b := hb ⟨n,hnk,rfl⟩
      exact ⟨x n,(le_max_left _ _).trans (hm.trans (le_add_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) ha'))),
        (le_max_right _ _).trans (hm.trans (le_add_of_nonneg_left
          (mul_nonneg (Nat.cast_nonneg _) hc)))⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hnk)
    obtain ⟨u,hu,hw⟩ := ih m (by omega)
    obtain ⟨w,h₁,h₂⟩ := (u.join v).transfer (power_join ρ k m)
    rw [Source.mean_join] at h₁
    rw [Source.variance_join] at h₂
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨w,?_,?_⟩
    · rw [Nat.cast_add]
      linarith
    · rw [Nat.cast_add]
      linarith [le_mul_of_one_le_left hc hk']

end Preparation

end StrongAdditivity
