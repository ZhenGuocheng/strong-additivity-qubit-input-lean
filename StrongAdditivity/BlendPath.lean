import StrongAdditivity.ExpDerivative
import StrongAdditivity.HalfPower
import StrongAdditivity.PathLength
import StrongAdditivity.LinkCommutator

/-! # A path from exponential transport to a square root -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

def blendPath (X Y : CMatrix A) (t : ℝ) :=
  scaledExp (cfc Real.log X - cfc Real.log Y) (1-t) * halfPower X t * halfPower Y (1-t)

def blendSpeed (X Y : CMatrix A) (t : ℝ) :=
  (1/2 : ℝ) • (scaledExp (cfc Real.log X - cfc Real.log Y) (1-t) *
    (commMat (halfPower X t) (cfc Real.log X - cfc Real.log Y) * halfPower Y (1-t)))

omit [DecidableEq A] in
theorem blend_algebra (A₁ A₂ T U V : CMatrix A) (h₁ : (A₁-A₂) * T = T * (A₁-A₂))
    (h₂ : A₁ * U = U * A₁) :
    ((-(1/2 : ℝ) • ((A₁-A₂) * T)) * U + T * ((1/2 : ℝ) • (A₁ * U))) * V +
      T * U * (-(1/2 : ℝ) • (A₂ * V)) =
    (1/2 : ℝ) • (T * (commMat U (A₁-A₂) * V)) := by
  rw [h₁]
  simp only [Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,commMat,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  have h₃ : A₁ * (U * V) = U * (A₁ * V) := by rw [← Matrix.mul_assoc,h₂,Matrix.mul_assoc]
  rw [h₃]
  simp only [neg_smul,smul_sub]
  abel

theorem deriv_blendPath (X Y : CMatrix A) (t : ℝ) :
    HasDerivAt (blendPath X Y) (blendSpeed X Y t) t := by
  have hx : (cfc Real.log X).IsHermitian := IsSelfAdjoint.cfc
  have hy : (cfc Real.log Y).IsHermitian := IsSelfAdjoint.cfc
  have h := ((deriv_scaledExp_back (hx.sub hy) t).mul
    (deriv_scaledExp hx t)).mul (deriv_scaledExp_back hy t)
  simp only [Pi.mul_apply] at h
  rw [blend_algebra _ _ _ _ _ (scaledExp_comm (hx.sub hy) (1-t)) (scaledExp_comm hx t)] at h
  exact h

end StrongAdditivity
