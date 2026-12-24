import StrongAdditivity.DilutionFrames
import StrongAdditivity.PreparationRates
import StrongAdditivity.Witness

/-! # Exact preparation under a Schmidt number bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {d : ℕ} [NeZero d]

/-- Alice chooses a cyclic placement of the Schmidt weights. Bob
performs the corresponding deterministic right-frame change. -/
theorem prepare_pure (z : PureVector (A × B)) (h : schmidtRank z.amp ≤ d) :
    LOCC (bell d) z.state := by
  obtain ⟨y,he,hm⟩ := spread z h
  rw [← (equalLaw (Fin d)).mix_const z.state]
  refine .alice _ _ y _ ?_ (fun i _ => LOCC.onRight _ _ (he i).symm)
  rw [steers_iff,hm,bell,PureVector.maximallyEntangled_marginalB]

theorem prepare_mixed (ρ : State (A × B)) (h : SchmidtNumberLE ρ d) :
    LOCC (bell d) ρ := by
  classical
  obtain ⟨I,inst,w,z,rfl,hr⟩ := h
  exact LOCC.randomize _ w _ (fun i hi => prepare_pure _ (hr i hi))

end Preparation

end StrongAdditivity
