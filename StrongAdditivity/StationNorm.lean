import StrongAdditivity.SmoothStationarity

/-! # The dual norm in the stationarity equation and its two moment tests -/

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

/-- The norm estimate for the vector obtained by averaging the adjoint residuals. -/
theorem station_norm : DualSmall (I := I) (A := fun j => (w j).A) w.scale
    (fun j Z => F j fun S => ip (combine S.K Z) (S.residual (w j).Y (v.D j))) :=
  DualSmall.of_sequences fun _ hz => h.station hz

theorem pair_station {Z : w.Tuples} (hz : w.scale.Moderate fun j => tupleMass (Z j)) :
    w.scale.Fast fun j => F j fun S =>
      ip (combine S.K (Z j)) (S.residual (w j).Y (v.D j)) := by
  apply h.station_norm.apply _ hz
  filter_upwards [h.linear] with j hj
  intro r Z
  rw [← hj.scale]
  congr 1
  funext S
  rw [combine_smul,ip_comm,ip_smul,ip_comm]

theorem first_moment :
    w.scale.Fast fun j => F j fun S =>
      ip (combine S.K (v.D j)) (S.residual (w j).Y (v.D j)) :=
  h.pair_station v.mD

theorem cross_moment :
    w.scale.Fast fun j => F j fun S =>
      ip (combine S.K (v.Q j)) (S.residual (w j).Y (v.D j)) :=
  h.pair_station v.mQ

end SmoothProblem

end StrongAdditivity.IntegralProbe
