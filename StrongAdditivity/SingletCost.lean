import StrongAdditivity.ResourceEquivalence
import StrongAdditivity.PreparationLimit
import StrongAdditivity.BuresBounds

/-! # Operational cost in ebits with Bures accuracy and tensor powers of singlets -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

/-- In ebits per copy, with independent rate and Bures tolerances,
as in Hayden, Horodecki and Terhal, equation (6). -/
def SingletRate (ρ : State (A × B)) (e : ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ,
    |e - (m : ℝ) / n| ≤ δ ∧
    ∃ σ : State (TensorPower A n × TensorPower B n), LOCC (singlets m) σ ∧
      bures σ (ρ.tensorPowerBipartite n) ≤ ε

def singletCost (ρ : State (A × B)) := sInf {e : ℝ | SingletRate ρ e}

theorem rate_units (e : ℝ) (m n : ℕ) :
    |rate m n - e * Real.log 2| = |e - (m : ℝ) / n| * Real.log 2 := by
  rw [abs_sub_comm,rate,show e * Real.log 2 - m * Real.log 2 / n =
    (e - (m : ℝ)/n) * Real.log 2 by ring,abs_mul,abs_of_pos (Real.log_pos one_lt_two)]

theorem singlet_rate_iff (ρ : State (A × B)) (e : ℝ) :
    SingletRate ρ e ↔ Achievable ρ (e * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro h ε he
    obtain ⟨n,hn,m,hm,σ,hs,hd⟩ := h _ (half_pos he) _ (div_pos (half_pos he) hl)
    refine ⟨n,hn,m,?_,σ,(singlet_iff m σ).mp hs,?_⟩
    · rw [rate_units]
      exact ((le_div_iff₀ hl).mp hm).trans_lt (half_lt_self he)
    exact ((trace_le_bures _ _).trans hd).trans_lt (half_lt_self he)
  intro h ε he δ hd
  have hp : 0 < min (δ * Real.log 2) (ε^2 / 8) := lt_min (mul_pos hd hl) (by positivity)
  obtain ⟨n,hn,m,hm,σ,hs,hx⟩ := h _ hp
  rw [rate_units] at hm
  refine ⟨n,hn,m,(lt_of_mul_lt_mul_right (hm.trans_le (min_le_left _ _)) hl.le).le,
    σ,(singlet_iff m σ).mpr hs,?_⟩
  have hu := hx.trans_le (min_le_right _ _)
  nlinarith [bures_sq σ (ρ.tensorPowerBipartite n)]

theorem singlet_least (ρ : State (A × B)) :
    IsLeast {e : ℝ | SingletRate ρ e} (EC ρ / Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · change SingletRate _ _
    rw [singlet_rate_iff,div_mul_cancel₀ _ hl.ne']
    exact (least_rate ρ).1
  exact fun e h => (div_le_iff₀ hl).mpr (((singlet_rate_iff ρ e).mp h).lower)

theorem singlet_eq (ρ : State (A × B)) : singletCost ρ = EC ρ / Real.log 2 :=
  (singlet_least ρ).csInf_eq

theorem singlet_nats (ρ : State (A × B)) : singletCost ρ * Real.log 2 = operationalCost ρ := by
  rw [singlet_eq,operational_eq,div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

end Preparation

end StrongAdditivity
