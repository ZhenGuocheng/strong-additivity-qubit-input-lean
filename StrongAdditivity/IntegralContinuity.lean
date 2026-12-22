import StrongAdditivity.IntegralScore
import StrongAdditivity.PeakCompact

/-! # Continuity of the objective at fixed block size -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ : ℝ}

omit [DecidableEq I] in
theorem continuous_mixInt (m : Matching I) (i : I) :
    Continuous fun Z : I → CMatrix A => mixInt m i Z (Ioc 0 1) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  let b := tupleMass X + 1
  have hh : ∀ᶠ Z in 𝓝 X, tupleMass Z ≤ b :=
    continuous_mass_blocks.continuousAt.eventually (ge_mem_nhds (show tupleMass X < b by
      unfold b; linarith))
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 1))
    (F := fun Z t => density t * mixing m i Z t) (fun t => 4*b*(density t * √t))
    (Eventually.of_forall fun Z => (mix_weight m i Z zero_le_one le_rfl).1.aestronglyMeasurable)
    ?_ ((root_integrable zero_le_one).const_mul (4*b)) ?_
  · filter_upwards [hh] with Z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos ht.1),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mix_bound m i Z ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))) (density_pos ht.1).le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hc (k) : Continuous (fun Z : I → CMatrix A => rowG Z k) :=
    (continuous_apply k).matrix_mul (continuous_apply k).matrix_conjTranspose
  exact ((continuous_const (y := density t)).mul
    (continuous_mixGain (hc i) ((continuous_const (y := t)).smul (hc (m.mate i)))
      (fun Z => rowG_pos Z i) (fun Z => smul_nonneg ht.1.le (rowG_pos Z _)))).tendsto X

omit [DecidableEq I] in
theorem penalty_cont (u : Regulation I) :
    Continuous fun Z : I → CMatrix A => penalty u Z (Ioc 0 1) := by
  have hh : Continuous (adjBlocks (I := I) (D := A) (F := A)) :=
    continuous_pi fun i => (continuous_apply i).matrix_conjTranspose
  exact (continuous_finsetSum Finset.univ (fun i _ => continuous_mixInt u.row i)).add
    (continuous_finsetSum Finset.univ (fun i _ => (continuous_mixInt u.col i).comp hh))


theorem probe_cont {S : Parameter → GainMap I} (hs : Joint S) :
    Continuous (value (probeAverage S) (A := A)) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  obtain ⟨U,hU,hx⟩ := exists_compact_mem_nhds X
  obtain ⟨b,hb⟩ := (isCompact_univ.prod hU).exists_bound_of_continuousOn
    (hs (D := A)).continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (μ := parameterMeasure)
    (F := fun Z p => probeDensity p * (S (coordinates p)).value Z) (fun p => probeDensity p*b)
    (Eventually.of_forall fun Z => (value_integrable hs probe_integrable
      continuous_coordinates Z).aestronglyMeasurable) ?_ (probe_integrable.mul_const b) ?_
  · filter_upwards [hx] with Z hz
    refine Eventually.of_forall fun p => ?_
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ probeDensity p from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hb (coordinates p,Z) ⟨mem_univ _,hz⟩) (Real.exp_pos _).le
  refine Eventually.of_forall fun p => ?_
  exact ((continuous_const (y := probeDensity p)).mul
    ((hs (D := A)).comp ((continuous_const (y := coordinates p)).prodMk continuous_id'))).tendsto X

theorem pair_cont (o : Ordering u) :
    Continuous (pairObjective (A := A) o) := by
  have hu : Continuous (value (probeSum o) (A := A)) :=
    (continuous_finsetSum o.rows fun _ _ => probe_cont (joint_row _)).add
      (continuous_finsetSum o.cols fun _ _ => probe_cont (joint_col _))
  have he (i : I) : Continuous (fun Z : I → CMatrix A => hsSq (Z i)) :=
    Complex.continuous_re.comp ((continuous_apply i).matrix_mul
      (continuous_apply i).matrix_conjTranspose).matrix_trace
  rw [show pairObjective o = (fun Z : I → CMatrix A => 4 * value (probeSum o) Z +
      ∑ i, fee o i * hsSq (Z i)) from funext (fee_identity o)]
  exact (continuous_const.mul hu).add (continuous_finsetSum _ fun i _ => continuous_const.mul (he i))

omit [DecidableEq E] in
theorem objective_cont (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) :
    Continuous (objective (A := A) o K C) :=
  (continuous_J₀ K C).add (continuous_const.mul ((penalty_cont u).add (pair_cont o)))

end StrongAdditivity.IntegralProbe
