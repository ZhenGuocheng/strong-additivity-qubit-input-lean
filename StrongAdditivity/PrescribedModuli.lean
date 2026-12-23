import StrongAdditivity.NormalizedTuples
import StrongAdditivity.SupportingModuli
import StrongAdditivity.ScoreContinuous

/-! # The six-block estimate including zero blocks -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem masses_blocks (y : PureVector (Slot × (D × F))) :
    masses (blocks y) = (outcome y).weight := funext (block_weight y)

theorem positive_matrix (hs : SixBlockEstimate) (Y : Slot → Matrix D F ℂ)
    (hu : tupleMass Y = 1) (hp : ∀ i, 0 < masses Y i) :
    J₀ (StrongAdditivity.columns sixIso) 0 Y ≤ gainAt 0 (masses Y) := by
  have he : masses Y = (outcome (pack Y hu)).weight := masses_blocks (pack Y hu)
  rw [he] at hp ⊢
  simpa only [← J₀_eq,blocks_pack] using positive_blocks hs (pack Y hu) hp

theorem closed_matrix (hs : SixBlockEstimate) (Y : Slot → Matrix D F ℂ)
    (hu : tupleMass Y = 1) :
    J₀ (StrongAdditivity.columns sixIso) 0 Y ≤ gainAt 0 (masses Y) := by
  obtain ⟨U,hl,hp⟩ := positive_approximation hu
  have hj : ContinuousAt (J₀ (StrongAdditivity.columns sixIso) 0) Y :=
    (continuous_J₀ (D := D) (F := F) (StrongAdditivity.columns sixIso) 0).continuousAt
  have hg : Continuous (fun Z : Slot → Matrix D F ℂ => gainAt 0 (masses Z)) :=
    continuous_gainAt continuous_const masses_continuous
  refine le_of_tendsto_of_tendsto (hj.tendsto.comp hl) (hg.continuousAt.tendsto.comp hl) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact positive_matrix hs (U t) (hp t ht).1 (hp t ht).2

theorem prescribed_moduli (hs : SixBlockEstimate) (y : PureVector (Slot × (D × F))) :
    SixBound y := by
  have h := closed_matrix hs (blocks y) (blocks_unit y)
  rw [J₀_eq,masses_blocks,gainAt_zero,signedGain,blockObjective] at h
  simp only [charge,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at h
  unfold SixBound
  linarith only [h]

end Six

end StrongAdditivity
