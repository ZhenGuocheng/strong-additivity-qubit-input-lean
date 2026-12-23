import StrongAdditivity.SmoothTests
import StrongAdditivity.DefectIntegrable

/-! # Residual integrals for the two probes of Section S4 -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}

theorem smooth_integral_bound {v : w.Probe} {j : ℕ} {S : Parameter → GainMap I} {f : Parameter → ℝ}
    {T : Trial I (w j).A} {p : ℝ} (hr : 0 ≤ T.R) (ht : SmoothControls v a p j T)
    (hs : ∀ z, RegularComponent u B E a p (S z) true)
    (hc : Joint S) (hf : FiniteIntegral f)
    (he : ∀ p, f (coordinates p) = 4 * hsSq ((S (coordinates p)).residual (w j).Y (v.D j))) :
    |iterated f| ≤ 4 * probeAverage S T.test := by
  have hi := (test_integrable hc probe_integrable continuous_coordinates T hr).1
  have hpw (p : ℝ × ℝ) : 0 ≤ probeDensity p := (Real.exp_pos _).le
  rw [← product_integral hf,weighted,abs_of_nonneg]
  · unfold probeAverage integrate
    rw [← integral_const_mul]
    apply integral_mono hf (hi.const_mul 4)
    intro p
    dsimp only
    rw [he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ht _ _ (hs (coordinates p))).2 (hpw p)) (by norm_num)
  apply integral_nonneg
  intro p
  dsimp only [Pi.zero_apply]
  rw [he]
  exact mul_nonneg (hpw p) (mul_nonneg (by norm_num) (hsSq_nonneg _))

variable [DecidableEq E] [Nonempty I] {v : w.Probe} {h : CycleData u K C a}
    (s : SmoothTests v o h) (ha : a ≤ 1/2)
include s ha

theorem SmoothTests.row_integral {i : I} (hi : i ∈ o.rows) :
    w.scale.Fast fun j => iterated (rowSquare (w j).Y (v.N j) i (u.row.mate i)) := by
  apply s.fast.of_bound
  filter_upwards [s.control,s.terms] with j hj hj'
  exact (smooth_integral_bound (s.radius j) hj
    (fun z => (both_probes u B E i h.regular.pos ha (s.d.pos j) (s.d.small j) z).1)
    (joint_row _) (finite_row v j h.regular.pos ha i)
    (row_square (u.row.ne i).symm (fun l => w.block_unit l j) ((v.actions j).row i))).trans
      (hj'.shear i hi)

theorem SmoothTests.col_integral {i : I} (hi : i ∈ o.cols) :
    w.scale.Fast fun j => iterated (colSquare (w j).Y (v.N j) i (u.col.mate i)) := by
  apply s.fast.of_bound
  filter_upwards [s.control,s.terms] with j hj hj'
  exact (smooth_integral_bound (s.radius j) hj
    (fun z => (both_probes u B E i h.regular.pos ha (s.d.pos j) (s.d.small j) z).2)
    (joint_col _) (finite_col v j h.regular.pos ha i)
    (col_square (u.col.ne i).symm (fun l => w.block_unit l j) _)).trans
      (hj'.root i hi)

end StrongAdditivity.IntegralProbe
