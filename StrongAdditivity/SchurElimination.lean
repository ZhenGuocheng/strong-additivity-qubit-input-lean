import StrongAdditivity.SchurBlock

/-! # Eliminating the positive block in the displaced eigenvalue equation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem range_equation (hx : X.IsHermitian) (he : (X+s • T)*V = μ • V) :
    rangeBlock X T s μ * (activePart X * V) =
      -(s • (activePart X * T * (kerPart X * V))) := by
  have hq := congrArg (fun Z : CMatrix A => activePart X * Z) he
  change activePart X * ((X+s • T)*V) = activePart X * (μ • V) at hq
  rw [← Matrix.mul_assoc, Matrix.mul_add,active_mul_self hx,Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul,Matrix.mul_smul] at hq
  have hs : activePart X * T * V =
      activePart X * T * (kerPart X * V) + activePart X * T * (activePart X * V) := by
    rw [← Matrix.mul_add,split_space]
  rw [hs,smul_add] at hq
  have hd : rangeBlock X T s μ * activePart X =
      X + s • (activePart X * T * activePart X) - μ • activePart X := by
    rw [rangeBlock,Matrix.sub_mul,Matrix.add_mul,Matrix.add_mul,ker_active hx,
      self_mul_active hx,zero_add,Matrix.smul_mul,Matrix.smul_mul,active_idem hx,
      Matrix.mul_assoc (activePart X * T),active_idem hx]
  rw [← Matrix.mul_assoc,hd,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_assoc (activePart X * T),← hq]
  abel

theorem range_eliminate (hx : X.IsHermitian) (he : (X+s • T)*V = μ • V)
    (hd : (rangeBlock X T s μ).PosDef) :
    activePart X * V = -(s • (reducedInverse X T s μ * T * (kerPart X * V))) := by
  have h := congrArg (fun Z => (rangeBlock X T s μ)⁻¹ * Z) (range_equation hx he)
  rw [← Matrix.mul_assoc,pd_inv_mul hd,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_smul] at h
  calc
    _ = activePart X * (activePart X * V) := by rw [← Matrix.mul_assoc,active_idem hx]
    _ = _ := by
      rw [h,Matrix.mul_neg,Matrix.mul_smul,reducedInverse]
      simp only [Matrix.mul_assoc]

theorem schur_identity (hx : X.IsHermitian) (he : (X+s • T)*V = μ • V)
    (hd : (rangeBlock X T s μ).PosDef) :
    μ • (kerPart X * V) =
      s • (kerPart X * T * (kerPart X * V)) -
        s^2 • (kerPart X * (T * reducedInverse X T s μ * T) * (kerPart X * V)) := by
  have hp := congrArg (fun Z : CMatrix A => kerPart X * Z) he.symm
  rw [Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_add,ker_mul hx,zero_add,
    Matrix.mul_smul,Matrix.smul_mul] at hp
  have hs : kerPart X * T * V =
      kerPart X * T * (kerPart X * V) + kerPart X * T * (activePart X * V) := by
    rw [← Matrix.mul_add,split_space]
  rw [hp,hs, range_eliminate hx he hd,Matrix.mul_neg,Matrix.mul_smul,smul_add,
    smul_neg,smul_smul,← sq,← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

end StrongAdditivity.IntegralProbe
