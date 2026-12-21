import StrongAdditivity.GainCurvature
import Mathlib.Analysis.Convex.Jensen

/-! # Concavity on the closed simplex and the remaining scalar comparison -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set Filter Topology

theorem regularized_concave {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ (lawDomain Slot) (gainAt ε) := by
  refine ⟨convex_lawDomain Slot, ?_⟩
  intro p hp q hq a b ha hb hab
  have hc := (segment_concave hp hq hε).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [segmentLaw, smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, show 1 - b = a by linarith] using hc

theorem gain_concave : ConcaveOn ℝ (lawDomain Slot) (gainAt 0) := by
  refine ⟨convex_lawDomain Slot, ?_⟩
  intro p hp q hq a b ha hb hab
  have ht (u : Slot → ℝ) : Tendsto (fun ε => gainAt ε u) (𝓝[>] 0) (𝓝 (gainAt 0 u)) :=
    (continuous_gainAt continuous_id continuous_const).continuousWithinAt
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.smul (ht p)).add
      (tendsto_const_nhds.smul (ht q))) (ht (a • p + b • q))
    (eventually_mem_nhdsWithin.mono fun _ hε =>
      (regularized_concave hε).2 hp hq ha hb hab)

theorem six_concavity : SixConcavity := by
  intro J hJ w q p hp
  have hj := gain_concave.le_map_sum (w := w.weight) (p := fun j => (q j).weight)
    (fun i _ => w.nonneg i) w.sum (fun i _ => (q i).property)
  simp only [hp, smul_eq_mul, gainAt_zero] at hj
  exact hj

theorem six_from_blocks (hs : SixBlockEstimate)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (y : PureVector (Slot × (D × F))) : SixBound y :=
  six_of_scalar hs signed_phase_minimum six_concavity y

theorem scaled_of_blocks (hs : SixBlockEstimate)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω := strong_scaled_of_six d hd (six_from_blocks hs) ω h

end StrongAdditivity
