import StrongAdditivity.Channels
import StrongAdditivity.ChannelSymmetry
import QIT.Coding.Classical.HSW

/-!
# Single-use Holevo information

A compact optimization over the graph hull proves attainment. The maximum at
a fixed average agrees with Lean-QIT's unrestricted supremum over all finite
signal ensembles after converting from bits to nats.
-/

noncomputable section
namespace StrongAdditivity
open QIT Set
open scoped NNReal

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I]

/-- Single-use Holevo information in nats. -/
def chi (Φ : Channel A B) := Channel.holevoInformation.{0,0,0} Φ * Real.log 2

def rate (Φ : Channel A B) (w : Law I) (x : I → State A) :=
  entropy (Φ.applyState (w.mix x)) - ∑ i, w i * entropy (Φ.applyState (x i))

theorem rate_eq_hsw [DecidableEq I] (Φ : Channel A B) (w : Law I) (x : I → State A) :
    rate Φ w x = Φ.hswHolevoRate (w.ensemble x) * Real.log 2 := by
  rw [rate, Law.mix_channel, Channel.hswHolevoRate, Ensemble.holevoInformation_def,
    sub_mul, Finset.sum_mul]
  simp only [mul_assoc]
  rfl

theorem rate_le_fixed (Φ : Channel A B) (w : Law I) (x : I → State A) :
    rate Φ w x ≤ fixedChi Φ (w.mix x) := by
  have h := roof_convex (signal_continuous Φ) w x
  exact sub_le_sub_left (h.trans (w.mean_mono fun i _ => outputRoof_le Φ (x i))) _

theorem fixed_attained (Φ : Channel A B) (ρ : State A) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (x : J → PureVector A),
      w.mix (fun j => (x j).state) = ρ ∧ rate Φ w (fun j => (x j).state) = fixedChi Φ ρ := by
  obtain ⟨J, inst, w, x, _, he, ht⟩ := roof_attained (signal_continuous Φ) ρ
  refine ⟨J, inst, w, x, he, ?_⟩
  rw [rate, he, fixedChi, outputRoof, ← ht]
  rfl

theorem rate_le_chi (Φ : Channel A B) (w : Law I) (x : I → State A) : rate Φ w x ≤ chi Φ := by
  classical
  rw [rate_eq_hsw, chi, Channel.holevoInformation]
  exact mul_le_mul_of_nonneg_right
    (le_csSup Φ.holevoInformationValues_bddAbove ⟨I, inferInstance, inferInstance, w.ensemble x, rfl⟩)
    (Real.log_pos one_lt_two).le

theorem fixed_le_chi (Φ : Channel A B) (ρ : State A) : fixedChi Φ ρ ≤ chi Φ := by
  obtain ⟨J, inst, w, x, _, he⟩ := fixed_attained Φ ρ
  exact he.symm.trans_le (rate_le_chi Φ w _)

theorem chi_le_of_fixed [Nonempty A] (Φ : Channel A B) {c : ℝ}
    (h : ∀ ρ, fixedChi Φ ρ ≤ c) : chi Φ ≤ c := by
  rw [chi, Channel.holevoInformation, ← le_div_iff₀ (Real.log_pos one_lt_two)]
  apply csSup_le Φ.holevoInformationValues_nonempty
  rintro _ ⟨J, inst, dec, M, rfl⟩
  let w : Law J := ⟨fun j => M.probs j, M.prob_nonneg, by
    rw [← NNReal.coe_sum, M.weights_sum]; rfl⟩
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have hh := (rate_le_fixed Φ w M.states).trans (h _)
  rw [rate_eq_hsw] at hh
  exact hh

theorem costs_graph_compact {g : PureVector A → ℝ} (hg : Continuous g) :
    IsCompact {p : State A × ℝ | p.2 ∈ costs g p.1} := by
  have hc := graphHull_compact hg
  apply IsCompact.of_isClosed_subset (isCompact_univ.prod (hc.image continuous_snd))
  · exact hc.isClosed.preimage ((State.continuous_matrix.comp continuous_fst).prodMk continuous_snd)
  · intro p hp
    exact ⟨mem_univ _, ⟨(p.1.matrix, p.2), hp, rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- The supremum of the Holevo rates is attained by a fixed average and
a pure-state ensemble attaining its output roof. -/
theorem chi_attained [Nonempty A] (Φ : Channel A B) :
    ∃ ρ : State A, fixedChi Φ ρ = chi Φ := by
  let g := signal Φ
  let q : State A × ℝ → ℝ := fun p => entropy (Φ.applyState p.1) - p.2
  have hq : Continuous q :=
    (entropy_continuous.comp (Φ.applyState_continuous.comp continuous_fst)).sub continuous_snd
  let ρ₀ := (basisKet (Classical.arbitrary A)).state
  obtain ⟨⟨ρ, t⟩, ht, h⟩ := (costs_graph_compact (signal_continuous Φ)).exists_isMaxOn
    ⟨(ρ₀, roof g ρ₀), roof_mem (signal_continuous Φ) ρ₀⟩ hq.continuousOn
  refine ⟨ρ, (fixed_le_chi Φ ρ).antisymm (chi_le_of_fixed Φ ?_)⟩
  intro σ
  have hs := h (a := (σ, roof g σ)) (roof_mem (signal_continuous Φ) σ)
  change fixedChi Φ σ ≤ entropy (Φ.applyState ρ) - t at hs
  change t ∈ costs (signal Φ) ρ at ht
  exact hs.trans (sub_le_sub_left (roof_le (signal_continuous Φ) ht) _)

theorem fixed_nonneg (Φ : Channel A B) (ρ : State A) : 0 ≤ fixedChi Φ ρ :=
  sub_nonneg.mpr (outputRoof_le _ _)

theorem chi_nonneg [Nonempty A] (Φ : Channel A B) : 0 ≤ chi Φ :=
  (fixed_nonneg Φ (basisKet (Classical.arbitrary A)).state).trans (fixed_le_chi _ _)

end StrongAdditivity
