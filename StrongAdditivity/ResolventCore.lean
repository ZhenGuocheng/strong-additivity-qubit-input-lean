import StrongAdditivity.ParallelIntegral

/-! # Order and dilation of the middle operator in the gradient resolvent formula -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

def core (X E : CMatrix A) (z : ℝ) :=
  ∫ t : ℝ in Ioi 0, weight t • middle X (t • E) z

def kernel (X E : CMatrix A) (z : ℝ) := green X z * core X E z * green X z

theorem core_int (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => weight t • middle X (t • E) z) (Ioi 0) :=
  parallel_integrable (shifted_pd hx hz) he

theorem core_nonneg (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 < z) : 0 ≤ core X E z := by
  unfold core
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact smul_nonneg (weight_pos ht).le (parallelSum_nonneg (shifted_pd hx hz)
    (smul_nonneg (mem_Ioi.mp ht).le he))

theorem kernel_nonneg (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 < z) : 0 ≤ kernel X E z := by
  simpa only [(green_pd hx hz).isHermitian.eq,kernel] using
    ((nonneg_iff_posSemidef.mp (core_nonneg hx he hz)).conjTranspose_mul_mul_same (green X z)).nonneg

theorem core_mono (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 < z) (hw : z ≤ w) :
    core X E z ≤ core X E w := by
  apply integral_mono_ae (core_int hx he hz) (core_int hx he (hz.trans_le hw))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact smul_le_smul_of_nonneg_left (middle_mono hx (smul_nonneg (mem_Ioi.mp ht).le he) hz hw)
    (weight_pos ht).le

theorem core_growth (hx : 0 ≤ X) (he : 0 ≤ E) (hz : 0 < z) (hb : 1 ≤ b) :
    core X E (b*z) ≤ b ^ (1-1/64 : ℝ) • core X E z := by
  have hb' := zero_lt_one.trans_le hb
  let f := fun t : ℝ => weight t • middle X (t • E) (b*z)
  have hc := integral_comp_mul_left_Ioi' f 0 hb'
  rw [mul_zero,← integral_smul] at hc
  have hi := (scale_integrable hb' f).mpr (core_int hx he (mul_pos hb' hz))
  unfold core
  rw [← hc,← integral_smul]
  refine integral_mono_ae hi (Integrable.smul (b ^ (1-1/64:ℝ)) (core_int hx he hz)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  have hn := smul_nonneg ht'.le he
  have hm := middle_scale hx hn hz hb
  dsimp only [f]
  rw [smul_smul,← smul_smul b t E]
  refine (smul_le_smul_of_nonneg_left hm (mul_pos hb' (weight_pos (mul_pos hb' ht'))).le).trans ?_
  rw [smul_smul,smul_smul]
  refine smul_le_smul_of_nonneg_right ?_ (parallelSum_nonneg (shifted_pd hx hz) hn)
  rw [mul_comm _ b,show (1-1/64:ℝ) = 1+(-(1/64)) by ring,Real.rpow_add hb',Real.rpow_one,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_dilation ht' hb) hb'.le

end StrongAdditivity.IntegralProbe
