import StrongAdditivity.CopyGram

/-! # Schur reduction of the lower diagonal block -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

def resolvent (d : A → ℝ) (Z : CMatrix A) (b z : ℝ) :=
  √z • (invRoot d 1 z * Z * invRoot d b z)

def lower (d : A → ℝ) (Z : CMatrix A) (b h z : ℝ) :=
  upper d Z h z - cross d Z b h *
    (invRoot d b z * invRoot d b z) * (cross d Z b h)ᴴ

theorem complement (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    lower d Z b h z = base d 1 z +
      h^2 • (z • (Z * (invRoot d b z * invRoot d b z) * Zᴴ)) := by
  let B := invRoot d b z
  have he : cross d Z b h * (B*B) * (cross d Z b h)ᴴ =
      h^2 • (Z * (b^2 • (realDiag d * (B*B) * realDiag d)) * Zᴴ) := by
    simp only [cross,conjTranspose_smul,star_trivial,conjTranspose_mul,realDiag_adjoint,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
    rw [← sq,mul_pow]
  have hh := congrArg (fun X : CMatrix A => Z * X * Zᴴ) (residual d b hz)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hh
  rw [lower,upper,he,add_sub_assoc,← smul_sub]
  simp only [Matrix.mul_smul,Matrix.smul_mul] at *
  rw [hh]

theorem normalized_complement (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    invRoot d 1 z * lower d Z b h z * invRoot d 1 z =
      1 + h^2 • (resolvent d Z b z * (resolvent d Z b z)ᴴ) := by
  have hh (c : ℝ) : (invRoot d c z)ᴴ = invRoot d c z := realDiag_adjoint _
  rw [complement d Z b h hz,Matrix.mul_add,Matrix.add_mul,inv_base_inv _ _ hz,
    resolvent,conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,hh,hh]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq (√z),Real.sq_sqrt hz.le,Matrix.mul_assoc]

end StrongAdditivity.Shear
