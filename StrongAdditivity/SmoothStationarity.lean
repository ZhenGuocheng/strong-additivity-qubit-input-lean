import StrongAdditivity.GradientNorm
import StrongAdditivity.FirstActions
import StrongAdditivity.TestOptimal

/-! # The averaged stationarity equation and the right logarithm pairing -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {v : w.Probe} {d : Level w.scale} {F : ℕ → Average I} {M : ℕ → CMatrix I} {a : ℝ}
    [Nonempty I] (h : SmoothProblem v d F M a)
include h

namespace SmoothProblem
variable {Z : w.Tuples} (hz : w.scale.Moderate fun j => tupleMass (Z j))
include hz

theorem row_pair :
    w.scale.Fast fun j => F j (fun S => ip (combine S.K (Z j))
      (S.rightLog (w j).Y (v.D j))) - costPair (M j) (v.D j) (Z j) := by
  apply ((DecayScale.Moderate.const w.scale (2:ℝ)⁻¹).mul_fast
    (h.use_gradient (v.mFromRow hz))).mono
  filter_upwards [h.linear] with j hj
  let _ : Nonempty (w j).A := nonempty_of_mass
    (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  rw [Probe.fromRow,first_row hj (h.logs j) (v.actions j) (h.linked j),
    inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_rfl

theorem col_pair :
    w.scale.Fast fun j => F j (fun S => ip (combine S.K (Z j))
      (S.leftLog (w j).Y (v.T j))) - costPair (M j) (v.T j) (Z j) := by
  apply ((DecayScale.Moderate.const w.scale (2:ℝ)⁻¹).mul_fast
    (h.use_gradient (v.mFromCol hz))).mono
  filter_upwards [h.linear] with j hj
  let _ : Nonempty (w j).A := nonempty_of_mass
    (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  rw [Probe.fromCol,first_col hj (h.logs j) (v.actions j) (h.linked j),
    inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_rfl

theorem replace_left :
    w.scale.Fast fun j => F j (fun S => ip (combine S.K (Z j)) (S.leftLog (w j).Y (v.D j))) -
      F j (fun S => ip (combine S.K (Z j)) (S.leftLog (w j).Y (v.T j))) := by
  have he : w.scale.Negligible (fun j => d.rate j ^ 2)
      (fun j => √(tupleMass (v.D j - v.T j))) := by
    apply ((DecayScale.Moderate.const w.scale (√(Fintype.card I : ℝ))).mul_negligible
      (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 128))).of_bound
    filter_upwards [h.compatible] with j hj
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (h.weighted (hz.sqrt.mul_negligible
    ((ceiling_moderate I B d h.pos).mul_negligible he))).of_bound
  filter_upwards [h.linear] with j hj
  exact left_replacement hj (h.logs j) _ _ _

/-- Stationarity tested against any polynomially bounded sequence of block tuples. -/
theorem station :
    w.scale.Fast fun j =>
      F j (fun S => ip (combine S.K (Z j)) (S.residual (w j).Y (v.D j))) := by
  apply ((((h.replace_left hz).add (h.col_pair hz)).sub (h.row_pair hz)).sub
    (cost_error v h.size hz)).mono
  filter_upwards [h.linear] with j hj
  rw [residual_pair hj (h.logs j),costPair_sub_left]
  exact (congrArg abs (by ring)).le

omit hz in
theorem first_pair :
    w.scale.Fast fun j => (blockCost (M j) (v.D j)).re -
      F j (fun S => ip (combine S.K (v.D j)) (S.rightLog (w j).Y (v.D j))) := by
  apply (h.row_pair v.mD).mono
  exact Eventually.of_forall fun j => (abs_sub_comm _ _).le

end SmoothProblem

end StrongAdditivity.IntegralProbe
