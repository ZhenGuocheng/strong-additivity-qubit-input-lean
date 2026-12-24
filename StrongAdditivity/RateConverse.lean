import StrongAdditivity.PreparationRates
import StrongAdditivity.PenaltyLimit
import QIT.Util.TensorPower

/-! # Every achievable rate dominates the regularized formation cost -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem input_bound {m : ℕ} {σ : State (A × B)} (h : LOCC (input m) σ) :
    EF σ ≤ m * Real.log 2 := by
  have he := h.dimension_bound
  simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using he

theorem converse_bound {ρ : State (A × B)} {m n : ℕ} {t ε : ℝ}
    (hn : 0 < n) (ht : 0 ≤ t) (he : 2 * ε ≤ t ^ 2) (h : Prepares ρ n m ε) :
    EC ρ ≤ rate m n + penalty (Fintype.card A) t := by
  obtain ⟨σ,hs,hd⟩ := h
  have hc := formation_continuity σ (ρ.tensorPowerBipartite n) ht
    ((mul_le_mul_of_nonneg_left hd.le (by norm_num : (0 : ℝ) ≤ 2)).trans he)
  rw [tensorPower_card] at hc
  have hu := hc.trans (add_le_add (input_bound hs) (penalty_power _ hn ht))
  have hp : 0 < (n : ℝ) := by positivity
  have hb := (per_copy ρ hn).trans (div_le_div_of_nonneg_right hu hp.le)
  rw [add_div,mul_div_cancel_left₀ _ hp.ne'] at hb
  exact hb

theorem Achievable.lower {ρ : State (A × B)} {r : ℝ} (h : Achievable ρ r) :
    EC ρ ≤ r := by
  by_contra! hn
  let b := (EC ρ - r) / 2
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨t,ht,hp⟩ := small_penalty (Fintype.card A) hb
  have he : 0 < min b (t^2 / 2) := lt_min hb (by positivity)
  obtain ⟨n,h₀,m,hr,ha⟩ := h _ he
  have hu := converse_bound h₀ ht.le (show 2 * min b (t^2 / 2) ≤ t^2 from
    by linarith [min_le_right b (t^2 / 2)]) ha
  have hw := (abs_lt.mp (hr.trans_le (min_le_left _ _))).2
  unfold b at hp hw
  linarith

end Preparation

end StrongAdditivity
