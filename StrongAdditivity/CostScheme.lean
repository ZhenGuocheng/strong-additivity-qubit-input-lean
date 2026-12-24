import StrongAdditivity.CostRadius
import StrongAdditivity.CostRelabel
import StrongAdditivity.CouplingMarginals
import QIT.Core.Map.ChoiCharacterization

/-! # A coupling map with a controlled entropy increase on its averaged marginals -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped Kronecker
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The map is completely positive but its total mass can depend on
both inputs. Each averaged first subsystem is the output of a channel. -/
structure Scheme (ρ : State (A × B)) (τ : State (C × D)) (e : ℝ) where
  T : MatrixMap ((A × B) × (A × B)) ((A × B) × (A × B))
  cp : T.IsCompletelyPositive
  Φ : Channel A A
  bound : Increase Φ e
  output : State ((A × B) × (A × B))
  local_eq : LocallySame (groupPairs output) τ
  value : T (ρ.prod ρ).matrix = output.matrix
  left (X : CMatrix (A × B)) :
    partialTraceB (partialTraceB (T (X.kronecker ρ.matrix))) = Φ.map (partialTraceB X)
  right (X : CMatrix (A × B)) :
    partialTraceB (partialTraceA (T (ρ.matrix.kronecker X))) = Φ.map (partialTraceB X)

theorem noise_left (ρ : State (A × B)) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (X : CMatrix (A × B)) :
    partialTraceB ((noise ρ hp hq).map X) = (noise ρ.marginalA hp hq).map (partialTraceB X) := by
  rw [noise_apply,noise_apply,partialTraceB_add,smul_B,smul_B,
    partialTraceB_smul,partialTraceB_trace,State.marginalA_matrix]

def Scheme.base : Scheme unitPair unitPair 0 where
  T := LinearMap.id
  cp := MatrixMap.isCompletelyPositive_id
  Φ := Channel.idChannel _
  bound := identity _
  output := unitPair.prod unitPair
  local_eq := unit_pair_left _
  value := rfl
  left X := by
    rw [LinearMap.id_apply,partialTraceB_kronecker,unitPair.trace_eq_one,
      Channel.idChannel_map_eq_linearMap_id,LinearMap.id_apply]
    change partialTraceB ((1:ℂ) • X) = _
    rw [one_smul]
  right X := by
    rw [LinearMap.id_apply,partialTraceA_kronecker,unitPair.trace_eq_one,
      Channel.idChannel_map_eq_linearMap_id,LinearMap.id_apply]
    change partialTraceB ((1:ℂ) • X) = _
    rw [one_smul]

theorem scheme_exists (ρ : State (A × B)) (ω : State ((A × B) × (A × B)))
    (hl : ω.marginalA = ρ) (hr : ω.marginalB = ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c*t^2 < 1/2 →
      ∃ σ : State ((A × B) × (A × B)),
      σ.matrix = (ρ.prod ρ).matrix + t • ((ρ.prod ρ).matrix - ω.matrix) ∧
        Nonempty (Scheme ρ (groupPairs σ) (radius (Fintype.card A) (c*t^2))) := by
  obtain ⟨K,hd⟩ := direction ρ ω hl hr
  obtain ⟨c,hc,hk⟩ := supported_cp (ρ.prod ρ) hd.supported
  refine ⟨c,hc,fun t ht => ?_⟩
  have hp : 0 ≤ c*t^2 := by positivity
  have hq : c*t^2 < 1 := by linarith
  let T := perturb (ρ.prod ρ) K c t
  have hcp : T.IsCompletelyPositive := perturb_cp _ hk ht.le
  let σ : State ((A × B) × (A × B)) := {
    matrix := T (ρ.prod ρ).matrix
    pos := MatrixMap.isCompletelyPositive_mapsPositive T hcp _ (ρ.prod ρ).pos
    trace_eq_one := by
      rw [← partialTraceB_trace]
      exact (congrArg Matrix.trace (hd.output_left hp hq.le ρ.matrix)).trans
        (((noise ρ hp hq.le).tracePreserving _).trans ρ.trace_eq_one) }
  refine ⟨σ,hd.product c t,⟨⟨T,hcp,noise ρ.marginalA hp hq.le,noise_increase _ hp hq,
    σ,⟨Equiv.refl _,Equiv.refl _,State.ext rfl⟩,rfl,?_,?_⟩⟩⟩
  · intro X
    exact (congrArg partialTraceB (hd.output_left hp hq.le X)).trans (noise_left ρ hp hq.le X)
  · intro X
    exact (congrArg partialTraceB (hd.output_right hp hq.le X)).trans (noise_left ρ hp hq.le X)

end MarginalCost

end StrongAdditivity
