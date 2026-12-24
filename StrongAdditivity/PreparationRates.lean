import StrongAdditivity.ProtocolEntropy
import StrongAdditivity.UniformFrame
import StrongAdditivity.Powers

/-! # Operational rates for finite local preparation protocols -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open Filter
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def bell (d : ℕ) [NeZero d] :=
  PureVector.maximallyEntangled (Equiv.refl (Fin d))

/-- The resource in nats is the logarithm of the Schmidt dimension. -/
def input (m : ℕ) := bell (2 ^ m)

def rate (m n : ℕ) : ℝ := m * Real.log 2 / n

def Prepares (ρ : State (A × B)) (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ σ : State (TensorPower A n × TensorPower B n), LOCC (input m) σ ∧
    σ.normalizedTraceDistance (ρ.tensorPowerBipartite n) < ε

/-- A common tolerance for rate and distance is equivalent to allowing two
independent positive tolerances, by taking their minimum. -/
def Achievable (ρ : State (A × B)) (r : ℝ) : Prop :=
  ∀ ε > 0, ∃ n > 0, ∃ m, |rate m n - r| < ε ∧ Prepares ρ n m ε

/-- A stronger condition with preparation at every sufficiently large block length. -/
def AchievableTail (ρ : State (A × B)) (r : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ m, |rate m n - r| < ε ∧ Prepares ρ n m ε

theorem AchievableTail.achievable {ρ : State (A × B)} {r : ℝ}
    (h : AchievableTail ρ r) : Achievable ρ r := by
  intro ε he
  exact ((eventually_gt_atTop (0 : ℕ)).and (h ε he)).exists

/-- Infimum of rates of finite local protocols, in nats per output copy. -/
def operationalCost (ρ : State (A × B)) : ℝ := sInf {r : ℝ | Achievable ρ r}

end Preparation

end StrongAdditivity
