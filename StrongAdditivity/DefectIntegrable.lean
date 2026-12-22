import StrongAdditivity.DefectContinuity
import StrongAdditivity.ProbeIntegral
import StrongAdditivity.SampleBlocks
import StrongAdditivity.Probe

/-! # Absolute integrability of each individual logarithmic probe -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {a : ℝ} [Nonempty I] (v : w.Probe) (j : ℕ)

def FiniteIntegral (f : Parameter → ℝ) : Prop :=
  Integrable (fun p => probeDensity p * f (coordinates p)) parameterMeasure

theorem finite_of_bound {f : Parameter → ℝ} {b : ℝ}
    (hc : Continuous (fun p => f (coordinates p)))
    (hb : ∀ p, 0 ≤ f (coordinates p) ∧ f (coordinates p) ≤ b) : FiniteIntegral f := by
  apply (probe_integrable.mul_const b).mono'
    (probe_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  refine Eventually.of_forall fun p => ?_
  have hp : 0 ≤ probeDensity p := (Real.exp_pos _).le
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg hp (hb p).1)]
  exact mul_le_mul_of_nonneg_left (hb p).2 hp

variable (ha : 0 < a) (ha' : a ≤ 1/2)
include ha ha'

theorem defect_integrable {S : Parameter → GainMap I} {f : Parameter → ℝ}
    (hs : ∀ z, Admissible u B E a (S z) true)
    (hc : Continuous fun p => f (coordinates p))
    (he : ∀ p, f (coordinates p) =
      4 * hsSq ((S (coordinates p)).residual (w j).Y (v.D j))) : FiniteIntegral f := by
  have hu : a ≤ 1 := by linarith
  have hpos : 0 < gramFactor I a (v.b j ^ 2) :=
    (pow_pos (v.actions j).pos 2).trans_le (gramFactor_ge I ha hu (sq_nonneg _))
  let R := √(16 * gramFactor I a (v.b j ^ 2) * tupleMass (w j).Y)
  apply finite_of_bound (b := 4 * (R+R)^2) hc
  intro p
  have hr := GainMap.residual_le ((hs (coordinates p)).fit ha hu (v.actions j)).selected hpos
  rw [he,← HS_sq]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (HS_nonneg _) hr 2) (by norm_num)⟩

theorem finite_row (i : I) :
    FiniteIntegral (rowSquare (w j).Y (v.N j) i (u.row.mate i)) :=
  defect_integrable v j ha ha' (row_ok u B E i ha ha')
    (continuous_rowSquare _ _ _ _ (fun l => w.block_unit l j))
    (row_square (u.row.ne i).symm (fun l => w.block_unit l j) ((v.actions j).row i))

theorem finite_col (i : I) :
    FiniteIntegral (colSquare (w j).Y (v.N j) i (u.col.mate i)) :=
  defect_integrable v j ha ha' (col_ok u B E i ha ha')
    (continuous_colSquare _ _ _ _ (fun l => w.block_unit l j))
    (col_square (u.col.ne i).symm (fun l => w.block_unit l j) _)

end StrongAdditivity.IntegralProbe
