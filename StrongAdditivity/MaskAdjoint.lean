import StrongAdditivity.MaskedDirection

/-! # Antisymmetry of the truncated logarithmic difference -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A}

omit [Fintype A] [DecidableEq A] in
theorem logMask_adj (t : ℝ) (x y : A → ℝ) (M : CMatrix A) :
    (logMask t x y M)ᴴ = -logMask t y x Mᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply,logMask,Matrix.of_apply]
  rw [abs_sub_comm (logBin t (x j))]
  split
  · simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [← neg_sub (y i) (x j),Complex.ofReal_neg,mul_neg,mul_comm]
  · simp

theorem unmixed_adj (U V : BasisU A) (M : CMatrix A) :
    (unmixed U V M)ᴴ = unmixed V U Mᴴ := by
  simp [unmixed,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]

theorem unmixed_neg (U V : BasisU A) (M : CMatrix A) :
    unmixed U V (-M) = -unmixed U V M := by simp [unmixed]

namespace SquareFrame

theorem cutL_adj (F : SquareFrame Y) (G : SquareFrame X) (t : ℝ) (M : CMatrix A) :
    (F.cutL G t M)ᴴ = -G.cutL F t Mᴴ := by
  rw [cutL,unmixed_adj,logMask_adj,← mixed_adj,unmixed_neg]
  rfl

theorem cutR_adj (F : SquareFrame Y) (G : SquareFrame X) (t : ℝ) (M : CMatrix A) :
    (F.cutR G t M)ᴴ = -G.cutR F t Mᴴ := by
  rw [cutR,unmixed_adj,logMask_adj,← mixed_adj,unmixed_neg]
  rfl

end SquareFrame
end StrongAdditivity
