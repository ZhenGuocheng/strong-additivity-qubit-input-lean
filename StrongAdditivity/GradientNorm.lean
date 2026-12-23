import StrongAdditivity.SmoothProblem
import StrongAdditivity.DualSmall

/-! # The uniform gradient bound near a maximizer -/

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

theorem gradient_norm : DualSmall (I := I) (A := fun j => (w j).A) w.scale
    (fun j => firstForm (F j) (M j) (w j).Y) :=
  DualSmall.of_sequences fun _ hz => h.gradient hz

theorem use_gradient {Z : w.Tuples} (hz : w.scale.Moderate fun j => tupleMass (Z j)) :
    w.scale.Fast fun j => firstForm (F j) (M j) (w j).Y (Z j) := by
  apply h.gradient_norm.apply _ hz
  filter_upwards [h.linear] with j hj
  exact fun r Z => first_scale hj _ _ Z r

end SmoothProblem

end StrongAdditivity.IntegralProbe
