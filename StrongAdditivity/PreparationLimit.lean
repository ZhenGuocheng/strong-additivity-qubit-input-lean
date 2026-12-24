import StrongAdditivity.TypicalApproximation
import StrongAdditivity.DilutionRates
import StrongAdditivity.SourceLengths
import StrongAdditivity.RateConverse

/-! # Operational entanglement cost and the regularized formation formula -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open Filter Topology
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

/-- A strict rate margin pays for the incomplete final block and for
rounding the number of entangled pairs to an integer. -/
theorem direct (ρ : State (A × B)) {r : ℝ} (hr : EC ρ < r) :
    AchievableTail ρ r := by
  obtain ⟨a,ha,har⟩ := exists_between hr
  obtain ⟨b,c,h⟩ := source_bounds ρ ha
  intro ε he
  filter_upwards [linear_gap b c har he,rounded_rates ((cost_nonneg ρ).trans hr.le) he]
    with n hg hm
  obtain ⟨m,hd,hm⟩ := hm
  obtain ⟨u,hx,hy⟩ := h n
  obtain ⟨ht,hv⟩ := hg _ _ hx hy
  exact ⟨m,hm,u.prepares ht he hd hv⟩

theorem direct_at_limit (ρ : State (A × B)) : AchievableTail ρ (EC ρ) := by
  intro ε he
  have hp := half_pos he
  filter_upwards [direct ρ (r := EC ρ + ε/2) (by linarith) _ hp] with n hn
  obtain ⟨m,hm,τ,hτ,hd⟩ := hn
  refine ⟨m,?_,τ,hτ,hd.trans (half_lt_self he)⟩
  rw [abs_lt] at hm ⊢
  constructor <;> linarith

theorem least_rate (ρ : State (A × B)) :
    IsLeast {r | Achievable ρ r} (EC ρ) :=
  ⟨(direct_at_limit ρ).achievable,fun _ h => Achievable.lower h⟩

theorem least_tail_rate (ρ : State (A × B)) :
    IsLeast {r | AchievableTail ρ r} (EC ρ) :=
  ⟨direct_at_limit ρ,fun _ h => (AchievableTail.achievable h).lower⟩

/-- The operational and regularized costs agree in natural units. -/
theorem operational_eq (ρ : State (A × B)) : operationalCost ρ = EC ρ :=
  (least_rate ρ).csInf_eq

theorem operational_limit (ρ : State (A × B)) :
    Tendsto (fun n : ℕ => EF (ρ.tensorPowerBipartite n) / n) atTop
      (𝓝 (operationalCost ρ)) := by
  rw [operational_eq]
  exact EC_limit ρ

end Preparation

end StrongAdditivity
