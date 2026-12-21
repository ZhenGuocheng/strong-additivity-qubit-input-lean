import StrongAdditivity.Frame

/-! # Mixed spectral coordinates for rectangular matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def between (U : BasisU A) (V : BasisU B) (X : Matrix A B ℂ) :=
  star (U : CMatrix A) * X * (V : CMatrix B)

theorem between_mul (U : BasisU A) (V : BasisU B) (W : BasisU C)
    (X : Matrix A B ℂ) (Y : Matrix B C ℂ) :
    between U W (X * Y) = between U V X * between V W Y := by
  simp only [between, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V : CMatrix B) (star _), V.2.2, Matrix.one_mul]

theorem between_sub (U : BasisU A) (V : BasisU B) (X Y : Matrix A B ℂ) :
    between U V (X - Y) = between U V X - between U V Y := by
  simp only [between, Matrix.mul_sub, Matrix.sub_mul]

theorem between_adj (U : BasisU A) (V : BasisU B) (X : Matrix A B ℂ) :
    between V U Xᴴ = (between U V X)ᴴ := by
  simp [between, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem between_trace (U : BasisU A) (V : BasisU B)
    (X : Matrix A B ℂ) (Y : Matrix B A ℂ) :
    (X * Y).trace.re = ∑ i, ∑ j, (between U V X i j * between V U Y j i).re := by
  have he : between U U (X * Y) = inFrame U (X * Y) := rfl
  rw [← inFrame_trace U, ← he, between_mul U V]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

theorem between_left {U : BasisU A} (V : BasisU B) {d : A → ℝ}
    {X : CMatrix A} (hx : inFrame U X = realDiag d) (Z : Matrix A B ℂ) (i : A) (j : B) :
    between U V (X * Z) i j = (d i : ℂ) * between U V Z i j := by
  rw [between_mul U U, show between U U X = realDiag d from hx, realDiag, Matrix.diagonal_mul]

theorem between_right (U : BasisU A) {V : BasisU B} {d : B → ℝ}
    {Y : CMatrix B} (hy : inFrame V Y = realDiag d) (Z : Matrix A B ℂ) (i : A) (j : B) :
    between U V (Z * Y) i j = between U V Z i j * (d j : ℂ) := by
  rw [between_mul U V, show between V V Y = realDiag d from hy, realDiag, Matrix.mul_diagonal]

theorem between_diff {U V : BasisU A} {x y : A → ℝ} {X Y : CMatrix A}
    (hx : inFrame U X = realDiag x) (hy : inFrame V Y = realDiag y) (i j : A) :
    between U V (X - Y) i j = ((x i - y j : ℝ) : ℂ) * between U V 1 i j := by
  have h₁ := between_left V hx 1 i j
  have h₂ := between_right U hy 1 i j
  rw [Matrix.mul_one] at h₁
  rw [Matrix.one_mul] at h₂
  rw [between_sub, Matrix.sub_apply, h₁, h₂, Complex.ofReal_sub, sub_mul, mul_comm _ (y j : ℂ)]

theorem between_cfc_diff {U V : BasisU A} {x y : A → ℝ} {X Y : CMatrix A}
    (hx : inFrame U X = realDiag x) (hy : inFrame V Y = realDiag y)
    (f : ℝ → ℝ) (i j : A) :
    between U V (cfc f X - cfc f Y) i j =
      Complex.ofReal (dslope f (y j) (x i)) * between U V (X - Y) i j := by
  rw [between_diff (frame_cfc hx f) (frame_cfc hy f), between_diff hx hy, ← mul_assoc,
    ← Complex.ofReal_mul, mul_comm (dslope _ _ _)]
  exact congrArg (fun r : ℝ => (r : ℂ) * between U V 1 i j) (sub_smul_dslope f (y j) (x i)).symm

end StrongAdditivity
