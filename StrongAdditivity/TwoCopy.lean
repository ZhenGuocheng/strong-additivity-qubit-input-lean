import StrongAdditivity.Rectangular
import StrongAdditivity.ScoreScale
import StrongAdditivity.ThinFactor

/-! # Upper triangular two-copy perturbations -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {D F A B : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def twoCopy (V Z : Matrix D F ℂ) (b h : ℝ) : Matrix (D ⊕ D) (F ⊕ F) ℂ :=
  fromBlocks V (h • Z) 0 (b • V)

def doubleIso (L : ReferenceIsometry D A) : ReferenceIsometry (D ⊕ D) (A ⊕ A) where
  matrix := fromBlocks L.matrix 0 0 L.matrix
  isometry := by
    simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,Matrix.mul_zero,
      Matrix.zero_mul,zero_add,add_zero,L.isometry,fromBlocks_one]

theorem twoCopy_embed (V Z : Matrix D F ℂ) (L : ReferenceIsometry D A)
    (R : ReferenceIsometry F B) (b h : ℝ) :
    twoCopy (L.matrix * V * R.matrixᴴ) (L.matrix * Z * R.matrixᴴ) b h =
      (doubleIso L).matrix * twoCopy V Z b h * (doubleIso R).matrixᴴ := by
  simp only [twoCopy,doubleIso,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_smul,
    Matrix.smul_mul,smul_zero]

theorem G_twoCopy_embed (V Z : Matrix D F ℂ) (L : ReferenceIsometry D A)
    (R : ReferenceIsometry F B) (b h : ℝ) :
    G (twoCopy (L.matrix * V * R.matrixᴴ) (L.matrix * Z * R.matrixᴴ) b h) =
      G (twoCopy V Z b h) := by
  rw [twoCopy_embed,G_isometries]

omit [DecidableEq D] [DecidableEq F] in
theorem trace_blocks (X : CMatrix D) (Y : Matrix D F ℂ) (Z : Matrix F D ℂ) (W : CMatrix F) :
    (fromBlocks X Y Z W).trace = X.trace + W.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

omit [DecidableEq D] [DecidableEq F] in
theorem hsInner_twoCopy (V Z W T : Matrix D F ℂ) (b h : ℝ) :
    hsInner (twoCopy V Z b h) (twoCopy W T b h) =
      ((1+b^2 : ℝ) : ℂ) * hsInner V W + ((h^2 : ℝ) : ℂ) * hsInner Z T := by
  simp only [hsInner,twoCopy,fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_smul,
    star_trivial,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    Matrix.mul_smul,Matrix.smul_mul,trace_blocks,Matrix.trace_add,Matrix.trace_smul,
    Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one,Complex.ofReal_pow]
  ring

omit [DecidableEq D] [DecidableEq F] in
theorem hsSq_twoCopy (V Z : Matrix D F ℂ) (b h : ℝ) :
    hsSq (twoCopy V Z b h) = (1+b^2) * hsSq V + h^2 * hsSq Z := by
  have he := congrArg Complex.re (hsInner_twoCopy V Z V Z b h)
  simp only [hsInner,Complex.add_re,Complex.re_ofReal_mul,Matrix.trace_mul_comm
    (twoCopy V Z b h)ᴴ, Matrix.trace_mul_comm Vᴴ, Matrix.trace_mul_comm Zᴴ] at he
  exact he

omit [Fintype D] in
theorem joined_diagonal (x y : D → ℝ) :
    fromBlocks (realDiag x) 0 0 (realDiag y) =
      realDiag (Sum.elim x y) := by
  ext (i|i) (j|j) <;> simp [realDiag,Matrix.diagonal_apply]

end StrongAdditivity
