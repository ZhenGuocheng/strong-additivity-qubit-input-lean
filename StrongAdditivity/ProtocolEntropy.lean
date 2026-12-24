import StrongAdditivity.LocalProtocols
import StrongAdditivity.EntropyBounds

/-! # A finite-round formation bound for the output of a protocol -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem LOCC.formation_le {x : PureVector (C × D)} {ρ : State (A × B)}
    (h : LOCC x ρ) : EF ρ ≤ entropy x.state.marginalA := by
  induction h with
  | finish z => exact (EF_pure z).le
  | alice x w y τ hs _ ih =>
    have he := entropy_concave w (fun i => (y i).state.marginalB)
    rw [(steers_iff ..).mp hs] at he
    rw [entropy_complement x]
    refine (EF_convex w τ).trans ((w.mean_mono ?_).trans he)
    intro i hi
    rw [← entropy_complement (y i)]
    exact ih i hi
  | bob x w y τ hs _ ih =>
    have he := entropy_concave w (fun i => (swapKet (y i)).state.marginalB)
    rw [(steers_iff ..).mp hs] at he
    simp only [swapKet_right] at he
    exact (EF_convex w τ).trans ((w.mean_mono ih).trans he)

theorem LOCC.dimension_bound {x : PureVector (C × D)} {ρ : State (A × B)}
    (h : LOCC x ρ) : EF ρ ≤ Real.log (Fintype.card C) :=
  h.formation_le.trans (entropy_le_log_card _)

end Preparation

end StrongAdditivity
