import StrongAdditivity.ProbeComparison
import StrongAdditivity.ShiftUniform

/-! # Uniform control of the cost and velocity errors on a probe -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}

namespace Probe
variable (v : w.Probe) (h : CycleData u K C a) (hu : u.Separated) (ho : w.Optimal) (d : w.Cut)

omit [DecidableEq E] in
theorem cost_error (Z : w.Tuples) (hz : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Fast (fun j => costPair (u.shifted C (u.optimum K C) (d.k j))
      (v.T j - v.D j) (Z j)) := by
  apply (((DecayScale.Moderate.const w.scale (u.costLimit C (u.optimum K C))).mul_fast
    v.error).mul_mod hz.sqrt).of_bound
  refine Eventually.of_forall fun j => ?_
  apply (costPair_bound _ _ _).trans
  rw [mass_sub_symm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (u.shifted_size _ _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

variable [Nonempty I]
include hu ho

theorem row_error (Z : w.Tuples) (hz : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Fast (fun j => u.first h.regular.orthogonal C (d.k j) (w j).Y (v.fromRow Z j)) :=
  w.stationary h.regular.orthogonal ho h.herm hu d (v.mFromRow hz)

theorem col_error (Z : w.Tuples) (hz : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Fast (fun j => u.first h.regular.orthogonal C (d.k j) (w j).Y (v.fromCol Z j)) :=
  w.stationary h.regular.orthogonal ho h.herm hu d (v.mFromCol hz)

end Probe
end StrongAdditivity.Regulation.Samples
