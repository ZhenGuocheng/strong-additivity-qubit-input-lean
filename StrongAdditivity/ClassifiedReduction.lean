import StrongAdditivity.MixedStar
import StrongAdditivity.RestrictLocal

/-! # The upper-rank branch through full local supports and Lemma S2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

theorem full_local_cases (hc : TwoRowCompression) (hs : SixBlockEstimate) :
    FullLocalPure := by
  intro B E D F _ _ _ _ _ _ _ _ z hl hr hu
  by_cases hb : Fintype.card B ≤ 2
  · exact small_of_compression hc z (Or.inl hb)
  by_cases he : Fintype.card E ≤ 2
  · exact small_of_compression hc z (Or.inr he)
  rcases support_classification z.state.marginalA (by omega) (by omega) hl hr hu with h|h
  · exact (strong_pure_iff z).mp (mixed_star hc _ h)
  · exact pure_scaled hs z h.scaled

theorem upper_via_classification (hc : TwoRowCompression) (hs : SixBlockEstimate) :
    UpperTwoPure := restrict_local (full_local_cases hc hs)

end StrongAdditivity
