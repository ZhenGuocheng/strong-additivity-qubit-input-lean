import StrongAdditivity.Channels
import StrongAdditivity.Relabel

/-!
# Necessary conditions for a minimum-output violation

The two dilation supports are the images of the actual input marginal
supports. The mixed-input statement uses a decomposition of the input,
not a bound on the rank of the mixed state.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def Violation (Φ : Channel A B) (Ψ : Channel C D) (τ : State (A × C)) :=
  entropy ((Φ.prod Ψ).applyState τ) < Smin Φ + Smin Ψ

theorem violation_excludes_strong (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (τ : State (A × C))
    (h : Violation V.outputChannel W.outputChannel τ) :
    ¬ StrongBound (liftState (V.prod W) τ) := fun he => h.not_ge (output_lower V W τ he)

theorem violation_supports (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) (τ : State (A × C))
    (h : Violation V.outputChannel W.outputChannel τ) :
    (3 ≤ τ.marginalA.matrix.rank ∧ ¬ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) ∧
    (3 ≤ τ.marginalB.matrix.rank ∧ ¬ UpperRankLE (imageSpace W (supp τ.marginalB)) 2) := by
  have hn := violation_excludes_strong V W τ h
  have hl : ¬ Eligible (liftState V τ.marginalA) :=
    fun he => hn (strongAt_of_eligible hA hB _ he _ (lift_left V W τ))
  have hr : ¬ Eligible (liftState W τ.marginalB) := by
    intro he
    apply hn
    rw [← strong_flip_iff]
    exact strongAt_of_eligible hA hB _ he _ (by rw [flip_left, lift_right])
  rw [eligible_lift_iff, not_or, not_le] at hl hr
  exact ⟨hl, hr⟩

/-- Equation on the Schmidt supports of *every* violating pure input. -/
theorem necessary_pure (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) (z : PureVector (A × C))
    (h : Violation V.outputChannel W.outputChannel z.state) :
    Module.finrank ℂ (supp z.state.marginalA) = Module.finrank ℂ (supp z.state.marginalB) ∧
    3 ≤ schmidtRank z.amp ∧
    ¬ UpperRankLE (imageSpace V (supp z.state.marginalA)) 2 ∧
    ¬ UpperRankLE (imageSpace W (supp z.state.marginalB)) 2 := by
  obtain ⟨⟨hl, hvl⟩, _, hwr⟩ := violation_supports hA hB V W z.state h
  exact ⟨(rank_left z).trans (rank_right z).symm, hl.trans_eq (rank_left z), hvl, hwr⟩

theorem lower_on_rank_two_marginal (hs : TwoBlockEstimate)
    (Φ : Channel A B) (Ψ : Channel C D) (τ : State (A × C))
    (hr : τ.marginalA.matrix.rank ≤ 2) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState τ) := by
  have h := output_lower Φ.krausStinespring Ψ.krausStinespring τ
    (strong_rank_two_of_scalar hs _ (by rwa [lift_left, rank_lift]))
  rwa [Channel.krausStinespring_outputChannel, Channel.krausStinespring_outputChannel] at h

theorem lower_on_schmidt_two (hs : TwoBlockEstimate)
    (Φ : Channel A B) (Ψ : Channel C D) (z : PureVector (A × C)) (hr : schmidtRank z.amp ≤ 2) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState z.state) :=
  lower_on_rank_two_marginal hs Φ Ψ z.state ((rank_left z).trans_le hr)

def SchmidtNumberLE (τ : State (A × C)) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : Law I) (z : I → PureVector (A × C)),
    w.mix (fun i => (z i).state) = τ ∧ ∀ i, 0 < w i → schmidtRank (z i).amp ≤ r

theorem lower_on_schmidt_number_two (hs : TwoBlockEstimate) (Φ : Channel A B) (Ψ : Channel C D)
    (τ : State (A × C)) (hr : SchmidtNumberLE τ 2) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState τ) := by
  obtain ⟨I, inst, w, z, rfl, hz⟩ := hr
  refine le_trans ?_ (mean_output_le (Φ.prod Ψ) w (fun i => (z i).state))
  exact (w.mean_const _).symm.trans_le
    (w.mean_mono (f := fun _ => Smin Φ + Smin Ψ)
      (fun i hi => lower_on_schmidt_two hs Φ Ψ (z i) (hz i hi)))

theorem necessary_mixed (hs : TwoBlockEstimate) (Φ : Channel A B) (Ψ : Channel C D)
    (τ : State (A × C)) (h : Violation Φ Ψ τ) : ¬ SchmidtNumberLE τ 2 :=
  fun he => h.not_ge (lower_on_schmidt_number_two hs Φ Ψ τ he)

end StrongAdditivity
