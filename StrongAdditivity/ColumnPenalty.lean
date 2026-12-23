import StrongAdditivity.GramMotion
import StrongAdditivity.ColumnCauchy
import StrongAdditivity.RadialCurve

/-! # The classical Hessian and the paired logarithmic acceleration -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {p r : Slot → ℝ} {t ε : ℝ} {H : RMat}

theorem pair_sum_right (X : RMat) (Y : Fin 3 → RMat) :
    pair X (∑ i, Y i) = ∑ i, pair X (Y i) := by simp only [Fin.sum_univ_three,pair_add]

namespace Axes
variable (e : Axes (gram (xRoot p) (yRoot p) ε))

theorem penalty (hp : ∀ i, 0 < p i) (r : Slot → ℝ) :
    fisher p r - gVelocity (toC (gram (xRoot p) (yRoot p) ε)) (toC (second p r)) =
      e.motionEnergy (r ∘ low) (r ∘ high) := by
  rw [e.velocity,second_trace,add_zero,fisher,sum_columns,second,pair_sum_right,
    ← Finset.sum_sub_distrib,motionEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : e.logarithm (i+1) i = e.logarithm i (i+1) :=
    congrArg (fun M : RMat => M i (i+1)) e.log_symm
  have hx : xRoot p i ^ 2 = p (low i) := Real.sq_sqrt (hp _).le
  have hy : yRoot p i ^ 2 = p (high i) := Real.sq_sqrt (hp _).le
  rw [cost_eq (xpos hp i) (ypos hp i),hx,hy,pair_block,hs,price,kappa]
  simp only [Function.comp_apply]
  ring

theorem curvature_nonpos (hp : ∀ i, 0 < p i) (hε : 0 < ε) (r : Slot → ℝ) :
    pair (first p r) (e.L (first p r)) - e.motionEnergy (r ∘ low) (r ∘ high) ≤ 0 :=
  sub_nonpos.mpr (e.hessian_bound (xpos hp) (ypos hp) hε (r ∘ low) (r ∘ high))

end Axes

end Six

end StrongAdditivity
