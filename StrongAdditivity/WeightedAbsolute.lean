import StrongAdditivity.WeightedTrace
import StrongAdditivity.CfcIntertwine

/-! # Identification of the weighted one-norm with the trace of the modulus -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A} {b : ℝ}

theorem sqrt_commuting (h : D.IsHermitian) (hc : D * X = X * D) :
    psdSqrt (Xᴴ*X) * D = D * psdSqrt (Xᴴ*X) := by
  have he := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,h.eq] at he
  have hx := posSemidef_conjTranspose_mul_self X
  rw [psdSqrt,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hx.nonneg]
  apply cfc_intertwines hx.isHermitian hx.isHermitian
  rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem weighted_one_trace (h : D.IsHermitian) (hc : D * X = X * D) :
    weightedOne D X = (weightedTrace D (psdSqrt (Xᴴ*X))).re := by
  let R := psdSqrt (Xᴴ*X)
  have he : R*D = D*R := sqrt_commuting h hc
  have hx : R*R = Xᴴ*X := psdSqrt_mul_self_of_posSemidef (posSemidef_conjTranspose_mul_self X)
  have hp : 0 ≤ D * R * D := by
    simpa only [h.eq] using ((psdSqrt_pos (Xᴴ*X)).conjTranspose_mul_mul_same D).nonneg
  have hh : (D*R*D)^2 = (X*D*D)ᴴ * (X*D*D) := by
    rw [sq,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,h.eq]
    calc
      _ = D*D*(R*R)*(D*D) := by
        rw [Matrix.mul_assoc D R D,he,← Matrix.mul_assoc D D R]
        conv_lhs => rhs; rw [Matrix.mul_assoc D D R,← he,← Matrix.mul_assoc D R D,← he]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hx]; simp only [Matrix.mul_assoc]
  have hq : psdSqrt ((X*D*D)ᴴ*(X*D*D)) = D * R * D := by
    rw [sq] at hh
    exact CFC.sqrt_unique hh hp
  rw [weightedOne,traceNorm,hq,weightedTrace,Matrix.trace_mul_cycle]

end StrongAdditivity
