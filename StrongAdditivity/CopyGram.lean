import StrongAdditivity.TwoCopy
import StrongAdditivity.SchurDiagonal

/-! # Shifted Gram matrix of a two-copy trial -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

def gram (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) :=
  twoCopy (realDiag d) Z b h * (twoCopy (realDiag d) Z b h)ᴴ

def upper (d : A → ℝ) (Z : CMatrix A) (h z : ℝ) :=
  base d 1 z + h^2 • (Z * Zᴴ)

def cross (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) :=
  (h*b) • (Z * realDiag d)

theorem shifted_gram (d : A → ℝ) (Z : CMatrix A) (b h z : ℝ) :
    gram d Z b h + z • 1 =
      fromBlocks (upper d Z h z) (cross d Z b h) (cross d Z b h)ᴴ (base d b z) := by
  have ho : (1:CMatrix (A ⊕ A)) = fromBlocks (1:CMatrix A) 0 0 (1:CMatrix A) :=
    fromBlocks_one.symm
  rw [gram,twoCopy,fromBlocks_conjTranspose,fromBlocks_multiply,ho,
    fromBlocks_smul,fromBlocks_add]
  simp only [upper,cross,base_eq,conjTranspose_smul,star_trivial,realDiag_adjoint,
    conjTranspose_zero,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    one_pow,one_smul,Matrix.zero_mul,Matrix.mul_zero,smul_zero,zero_add,add_zero,
    ← sq b,← sq h,mul_comm b h,add_right_comm _ (h^2 • _)]

theorem gram_pos (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) :
    0 ≤ gram d Z b h := (posSemidef_self_mul_conjTranspose _).nonneg

theorem gram_change (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) :
    (gram d Z b h).trace.re - (gram d Z b 0).trace.re = h^2 * hsSq Z := by
  have he (s : ℝ) : (gram d Z b s).trace = (upper d Z s 0).trace + (base d b 0).trace := by
    have ht := shifted_gram d Z b s 0
    rw [zero_smul,add_zero] at ht
    rw [ht]
    simp only [Matrix.trace,Fintype.sum_sum_type,Matrix.diag_apply,
      fromBlocks_apply₁₁,fromBlocks_apply₂₂]
  rw [he,he,upper,upper,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    hsSq,Complex.add_re,Complex.add_re,Complex.add_re,Complex.add_re,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  ring

end StrongAdditivity.Shear
