import StrongAdditivity.SkewCurvature

/-! # Reversing the quadratic-form inequality on skew matrices -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

def costInv (e : Axes A) (Z : RMat) : RMat :=
  Matrix.of fun i j => (e.slopeCost i j)⁻¹ * Z i j

theorem costInv_skew (hz : Zᵀ = -Z) : (e.costInv Z)ᵀ = -e.costInv Z := by
  ext i j
  have h : Z j i = -Z i j := congrArg (fun M : RMat => M i j) hz
  rw [Matrix.transpose_apply,costInv,Matrix.neg_apply,Matrix.of_apply,Matrix.of_apply,
    e.slopeCost_symm,h,mul_neg]

theorem costInv_bound (h : (toC A).PosDef) (ha : NegativeOff A) (hz : Zᵀ = -Z) :
    pair (e.costInv Z) (e.L (e.costInv Z)) ≤ pair (e.costInv Z) Z := by
  apply (e.skew_hessian h ha (e.costInv_skew hz)).trans_eq
  rw [pair_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [costInv,Matrix.of_apply]
  by_cases hc : e.slopeCost i j = 0
  · simp [hc]
  field_simp

/-- Inverting the form inequality by testing the dual form at D⁻¹Z. -/
theorem skew (h : (toC A).PosDef) (ha : NegativeOff A) (hz : Zᵀ = -Z) :
    (∑ i, ∑ j, (-A i j / e.kappa i j) * Z i j ^ 2) ≤ pair Z (e.omega Z) := by
  have h₁ := e.costInv_bound h ha hz
  have h₂ := e.dual_bound (e.costInv Z) Z
  have hu : pair (e.costInv Z) Z ≤ pair Z (e.omega Z) := by linarith only [h₁,h₂]
  refine le_trans (le_of_eq ?_) hu
  rw [pair_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [costInv,Matrix.of_apply,slopeCost,inv_div]
  ring

end Axes

end Six

end StrongAdditivity
