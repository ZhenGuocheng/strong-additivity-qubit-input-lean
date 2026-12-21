import StrongAdditivity.RowMeasurement
import StrongAdditivity.AlignedRoof
import StrongAdditivity.CrossReduction
import StrongAdditivity.Discard

/-! # From two-row entropy compression to the small local dimension case -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

def TwoRowCompression : Prop :=
  ∀ {E D F : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (y : PureVector ((Fin 2 × E) × (D × F))),
    ent (rootKet (outcome y)) + retained y ≤ entropy (groupPairs y.state).marginalA

variable {B E D F T : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype T] [DecidableEq T]

theorem two_row_basis (z : PureVector ((Fin 2 × E) × T)) :
    ∃ U : ReferenceIsometry E E,
      let y := ((reflIso (Fin 2)).prod U).applyPureVector z
      EF y.state.marginalA ≤ ent (rootKet (outcome y)) := by
  let X := fun i => Matrix.of (fun j k => z.amp ((i,j),k))
  obtain ⟨U,V,u,d,L,hu,hd,he⟩ := two_row_alignment X
  let y := ((reflIso (Fin 2)).prod (asIso U)).applyPureVector z
  have hm : ∀ i j k, u k i * (measureRight V y).amp (k,i,j) = (d i j : ℂ) * L j k := by
    intro i j k
    unfold y
    rw [measureRight_amp]
    exact he i j k
  have h := aligned_roof (measureRight V y) u d L hu hd hm
  rw [measureRight_state] at h
  rw [diag_eq_outcome] at h
  exact ⟨asIso U,h⟩

theorem qubit_of_compression (hc : TwoRowCompression)
    (z : PureVector ((Fin 2 × E) × (D × F))) : PureBound z := by
  obtain ⟨U,h⟩ := two_row_basis z
  apply (pureBound_local (reflIso (Fin 2)) U z).mp
  exact (add_le_add h (EF_le_retained _)).trans (hc _)

theorem small_left_of_compression (hc : TwoRowCompression)
    (z : PureVector ((B × E) × (D × F))) (hb : Fintype.card B ≤ 2) : PureBound z := by
  let f : B ↪ Fin 2 := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hb)
  let U := ReferenceIsometry.ofInjective f f.injective
  apply (pureBound_local U (reflIso E) z).mp
  exact qubit_of_compression hc _

theorem swap_both (z : PureVector ((B × E) × (D × F))) :
    PureBound (z.reindex ((Equiv.prodComm B E).prodCongr (Equiv.prodComm D F))) ↔
      PureBound z := by
  have hB : (z.state.reindex ((Equiv.prodComm B E).prodCongr (Equiv.prodComm D F))).marginalB =
      flip z.state.marginalB := by
    rw [← flip_left, ← flip_left z.state]
    have ht : flip (z.state.reindex ((Equiv.prodComm B E).prodCongr (Equiv.prodComm D F))) =
        (flip z.state).reindex ((Equiv.prodComm D F).prodCongr (Equiv.prodComm B E)) := by
      apply State.ext
      rfl
    rw [ht, State.marginalA_reindex_prodCongr]
    rfl
  rw [← strong_pure_iff, ← strong_pure_iff, PureVector.reindex_state, StrongBound, StrongBound,
    State.marginalA_reindex_prodCongr, hB]
  have he : groupPairs (z.state.reindex ((Equiv.prodComm B E).prodCongr (Equiv.prodComm D F))) =
      flip (groupPairs z.state) := by apply State.ext; rfl
  rw [he, EF_flip, EF_flip]
  change EF (flip z.state.marginalA) + _ ≤ _ ↔ _
  rw [EF_flip]

theorem small_of_compression (hc : TwoRowCompression) : OneSmallPure := by
  intro B E D F _ _ _ _ _ _ _ _ z h
  rcases h with h|h
  · exact small_left_of_compression hc z h
  · exact (swap_both z).mp (small_left_of_compression hc _ h)

theorem upper_two_of_compression (hc : TwoRowCompression) (hs : SixBlockEstimate) :
    UpperTwoPure := upper_two_reduction (small_of_compression hc) hs

end StrongAdditivity
