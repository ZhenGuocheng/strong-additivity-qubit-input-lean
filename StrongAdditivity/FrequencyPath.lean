import StrongAdditivity.FlowDerivative
import StrongAdditivity.BlendPath

/-! # An interpolation from the exponential of a log difference to relative imaginary powers -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

def path (H K : CMatrix A) (t s : ℝ) :=
  flow (H-K) (t*(1-s)) * flow H (t*s) * flow K (-t*s)

def speed (H K : CMatrix A) (t s : ℝ) :=
  (Complex.I * t) • (flow (H-K) (t*(1-s)) *
    (commMat (flow H (t*s)) (H-K) * flow K (-t*s)))

omit [DecidableEq A] in
theorem path_algebra (H K T U V : CMatrix A) (z : ℂ)
    (hd : (H-K) * T = T * (H-K)) (hu : H * U = U * H) :
    ((-z • ((H-K) * T)) * U + T * (z • (H * U))) * V + T * U * (-z • (K * V)) =
      z • (T * (commMat U (H-K) * V)) := by
  rw [hd]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,commMat,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_assoc]
  have h : H * (U * V) = U * (H * V) := by rw [← Matrix.mul_assoc,hu,Matrix.mul_assoc]
  rw [h]
  simp only [neg_smul,smul_sub]
  abel

theorem path_deriv {H K : CMatrix A} (h : H.IsHermitian) (k : K.IsHermitian) (t s : ℝ) :
    HasDerivAt (path H K t) (speed H K t s) s := by
  have h₁ : HasDerivAt (fun x => t*(1-x)) (-t) s := by
    simpa using (((hasDerivAt_id' s).const_sub 1).const_mul t)
  have h₂ (u : ℝ) : HasDerivAt (fun x => u*x) u s := by
    simpa using (hasDerivAt_id' s).const_mul u
  have hd := ((deriv_flow (h.sub k) h₁).mul (deriv_flow h (h₂ t))).mul (deriv_flow k (h₂ (-t)))
  simp only [Pi.mul_apply,Complex.ofReal_neg,mul_neg] at hd
  rw [path_algebra _ _ _ _ _ _ (flow_comm (h.sub k) _) (flow_comm h _)] at hd
  exact hd

end StrongAdditivity.Frequency
