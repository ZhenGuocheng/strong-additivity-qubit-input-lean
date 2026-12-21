import StrongAdditivity.ChannelSymmetry
import StrongAdditivity.Witness

/-!
# Restriction to the two Schmidt supports

The equivalence between low-input and low-Schmidt-rank exclusion does not
depend on either analytic estimate. The two restricted channels may differ.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def restrictInput (Φ : Channel A B) (V : ReferenceIsometry I A) : Channel I B :=
  Φ.comp (Channel.ofReferenceIsometry V)

theorem Smin_restrict [Nonempty I] (Φ : Channel A B) (V : ReferenceIsometry I A) :
    Smin Φ ≤ Smin (restrictInput Φ V) := by
  apply le_Smin_of_pure
  intro x
  rw [restrictInput, Channel.applyState_comp]
  exact Smin_le _ _

theorem restriction_output (Φ : Channel A B) (Ψ : Channel C D) (V : ReferenceIsometry I A)
    (y : PureVector (I × C)) :
    ((restrictInput Φ V).prod Ψ).applyState y.state =
      (Φ.prod Ψ).applyState (V.applyPureVector y).state := by
  have hi : Ψ.comp (Channel.idChannel C) = Ψ := by
    apply channel_ext
    ext X i j
    simp [Channel.comp, Channel.idChannel_map_eq_linearMap_id]
  have h := apply_prod_comp Φ Ψ (Channel.ofReferenceIsometry V) (Channel.idChannel C) y.state
  rw [hi] at h
  have hV : ((Channel.ofReferenceIsometry V).prod (Channel.idChannel C)).applyState y.state =
      (V.applyPureVector y).state := by
    apply State.ext
    rw [Channel.ofReferenceIsometry_prod_id_applyState_matrix]
    exact (V.rankOne_applyAmp y.amp).symm
  rw [hV] at h
  exact h

theorem Violation.flip {Φ : Channel A B} {Ψ : Channel C D} {τ : State (A × C)}
    (h : Violation Φ Ψ τ) : Violation Ψ Φ (StrongAdditivity.flip τ) := by
  rw [Violation, ← channel_flip, StrongAdditivity.flip, entropy_reindex, add_comm]
  exact h

theorem Violation.restrict {Φ : Channel A B} {Ψ : Channel C D} (V : ReferenceIsometry I A)
    (y : PureVector (I × C)) (h : Violation Φ Ψ (V.applyPureVector y).state) :
    Violation (restrictInput Φ V) Ψ y.state := by
  let : Nonempty I := y.state.marginalA.nonempty
  rw [Violation, restriction_output]
  exact h.trans_le (add_le_add (Smin_restrict _ _) le_rfl)

/-- Both input spaces can be reduced to the actual Schmidt rank, preserving
the joint output and never decreasing either separate minimum. -/
theorem compress_witness (Φ : Channel A B) (Ψ : Channel C D) (z : PureVector (A × C))
    (h : Violation Φ Ψ z.state) (hc : Fintype.card I = schmidtRank z.amp) :
    ∃ (V : ReferenceIsometry I A) (W : ReferenceIsometry I C) (u : PureVector (I × I)),
      ((restrictInput Φ V).prod (restrictInput Ψ W)).applyState u.state =
        (Φ.prod Ψ).applyState z.state ∧
      Violation (restrictInput Φ V) (restrictInput Ψ W) u.state := by
  obtain ⟨V, y, rfl⟩ := rank_expansion z (hc.trans (rank_left z).symm)
  let y' := y.reindex (Equiv.prodComm I C)
  have hy : y'.state = flip y.state := y.reindex_state _
  have hc' : Fintype.card I = y'.state.marginalA.matrix.rank := by
    rw [hy, flip_left]
    rw [← rank_right, apply_right] at hc
    exact hc
  obtain ⟨W, v, hv⟩ := rank_expansion y' hc'
  let u := v.reindex (Equiv.prodComm I I)
  have hu : u.state = flip v.state := v.reindex_state _
  refine ⟨V, W, u, ?_, ?_⟩
  · rw [hu, ← channel_flip, restriction_output, hv, hy, ← channel_flip, flip_twice,
      restriction_output]
  · have hvio := (h.restrict V y).flip
    rw [← hy, ← hv] at hvio
    rw [hu]
    exact (hvio.restrict W v).flip

/-- Excluding violations for all equal input dimensions at most two suffices
to exclude every pure witness of Schmidt rank at most two. -/
theorem no_low_schmidt_of_small_inputs
    (hs : ∀ r : ℕ, 0 < r → r ≤ 2 → ∀ (Φ : Channel (Fin r) B) (Ψ : Channel (Fin r) D),
      Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ)
    (Φ : Channel A B) (Ψ : Channel C D) (z : PureVector (A × C))
    (hr : schmidtRank z.amp ≤ 2) : ¬ Violation Φ Ψ z.state := by
  intro h
  let r := schmidtRank z.amp
  have hp : 0 < r := (rank_pos z.state.marginalA).trans_eq (rank_left z)
  obtain ⟨V, W, u, _, hu⟩ := compress_witness Φ Ψ z h (Fintype.card_fin r)
  rw [Violation, ← hs r hp hr] at hu
  exact hu.not_ge (Smin_le _ _)

end StrongAdditivity
