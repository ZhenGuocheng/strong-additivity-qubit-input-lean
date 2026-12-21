import StrongAdditivity.Criteria
import StrongAdditivity.Parallel

/-!
# Consequences for minimum output entropy and fixed-average Holevo information

First prove both consequences for an arbitrary partner directly on density
matrices. Then specialize the sufficient condition, keeping the two branches
of Theorem 1 separate.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- Superadditivity of the convex roof of output entropy, at every average
input and with every finite-dimensional partner. -/
structure StrongChannel (Φ : Channel A B) : Prop where
  bound : ∀ {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (Ψ : Channel C D) (τ : State (A × C)),
    outputRoof Φ τ.marginalA + outputRoof Ψ τ.marginalB ≤ outputRoof (Φ.prod Ψ) τ

theorem strongChannel_of_lift (V : ReferenceIsometry A (B × E))
    (h : ∀ ρ : State A, StrongAt (liftState V ρ)) : StrongChannel V.outputChannel := by
  constructor
  intro C D _ _ _ _ Ψ τ
  have hh := outputRoof_strong V Ψ.krausStinespring τ
    (h τ.marginalA _ (lift_left V Ψ.krausStinespring τ))
  rwa [Channel.krausStinespring_outputChannel] at hh

theorem StrongChannel.minimum {Φ : Channel A B} (h : StrongChannel Φ)
    [Nonempty A] [Nonempty C] (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ := by
  refine (Smin_product_le Φ Ψ).antisymm (le_Smin_of_pure _ ?_)
  intro z
  exact (add_le_add (Smin_le_roof Φ _) (Smin_le_roof Ψ _)).trans
    ((h.bound Ψ z.state).trans (outputRoof_le _ _))

theorem StrongChannel.fixed {Φ : Channel A B} (h : StrongChannel Φ) (Ψ : Channel C D)
    (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB -
      mutualNats ((Φ.prod Ψ).applyState τ) := by
  have hh := h.bound Ψ τ
  unfold fixedChi mutualNats
  rw [State.marginalA_applyState_prod, State.marginalB_applyState_prod]
  linarith

theorem StrongChannel.fixed_le {Φ : Channel A B} (h : StrongChannel Φ) (Ψ : Channel C D)
    (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB :=
  (h.fixed Ψ τ).trans (sub_le_self _ (mutual_nonneg _))

theorem strongChannel_dim_one (Φ : Channel A B) (ha : Fintype.card A ≤ 1) : StrongChannel Φ := by
  have h := strongChannel_of_lift Φ.krausStinespring (fun ρ => strongAt_rank_one _
    (by rw [rank_lift]; exact ρ.matrix.rank_le_card_width.trans ha))
  rwa [Channel.krausStinespring_outputChannel] at h

theorem strongChannel_pure_output (Φ : Channel A B) (hp : PureOutputRankLE Φ 1) :
    StrongChannel Φ := by
  have hu (ρ : State A) : UpperRankLE (supp (liftState Φ.krausStinespring ρ)) 1 := by
    rw [supp_lift, upperRank_image_iff, Channel.krausStinespring_outputChannel]
    exact fun x _ => hp x
  have h := strongChannel_of_lift Φ.krausStinespring (fun ρ => strongAt_upper_one _ (hu ρ))
  rwa [Channel.krausStinespring_outputChannel] at h

theorem strongChannel_qubit (hs : TwoBlockEstimate) (Φ : Channel A B)
    (ha : Fintype.card A ≤ 2) : StrongChannel Φ := by
  have h := strongChannel_of_lift Φ.krausStinespring (fun ρ => strongAt_rank_two hs _
    (by rw [rank_lift]; exact ρ.matrix.rank_le_card_width.trans ha))
  rwa [Channel.krausStinespring_outputChannel] at h

theorem strongChannel_output_rank (hs : UpperTwoPure) (Φ : Channel A B)
    (hp : PureOutputRankLE Φ 2) : StrongChannel Φ := by
  have hu (ρ : State A) : UpperRankLE (supp (liftState Φ.krausStinespring ρ)) 2 := by
    rw [supp_lift, upperRank_image_iff, Channel.krausStinespring_outputChannel]
    exact fun x _ => hp x
  have h := strongChannel_of_lift Φ.krausStinespring (fun ρ => strongAt_upper_two hs _ (hu ρ))
  rwa [Channel.krausStinespring_outputChannel] at h

/-- Corollary 2 for a qubit input. The partner has no dimension or rank
restriction. The only open estimate needed here is Lemma S1(i). -/
theorem qubit_minimum_of_scalar (hs : TwoBlockEstimate) [Nonempty A] [Nonempty C]
    (Φ : Channel A B) (Ψ : Channel C D) (ha : Fintype.card A ≤ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  (strongChannel_qubit hs Φ ha).minimum Ψ

theorem low_output_minimum (hs : UpperTwoPure) [Nonempty A] [Nonempty C]
    (Φ : Channel A B) (Ψ : Channel C D) (hp : PureOutputRankLE Φ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  (strongChannel_output_rank hs Φ hp).minimum Ψ

/-- The local hypothesis of Corollary 5 is about the support of a particular
average input, not the entire input space. -/
theorem fixedChi_on_support (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D) (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB -
        mutualNats ((V.outputChannel.prod Ψ).applyState τ) := by
  have hh := fixedChi_strong V Ψ.krausStinespring τ
    (strongAt_of_eligible hA hB _ ((eligible_lift_iff V τ.marginalA).mpr h) _
      (lift_left V Ψ.krausStinespring τ))
  rwa [Channel.krausStinespring_outputChannel] at hh

end StrongAdditivity
