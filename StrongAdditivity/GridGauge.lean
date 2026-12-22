import StrongAdditivity.SideUnitary
import StrongAdditivity.BinaryPeak

/-! # Invariance of the binary problem under local unitaries -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def rotate (U V : Bit → BasisU A) (W : BasisU (Bit × A)) (T : Grid A) : Grid A :=
  (onSide U * T.1 * onSide V,onSide U * T.2 * (W : Side A))

variable (U V : Bit → BasisU A) (W : BasisU (Bit × A)) (T : Grid A)

theorem rotate_cell (p : Cell) :
    cell (rotate U V W T).1 p =
      (U p.1 : CMatrix A) * cell T.1 p * (V p.2 : CMatrix A) := by
  change cell (onSide U * T.1 * onSide V) p = _
  rw [cell_right,cell_left]

theorem rotate_strip (i : Bit) :
    strip (rotate U V W T).2 i =
      (U i : CMatrix A) * strip T.2 i * (W : Side A) := by
  change strip (onSide U * T.2 * (W : Side A)) i = _
  rw [strip_mul,side_left]

theorem rotate_size : size (rotate U V W T) = size T := by
  change hsSq ((sideU U : Side A) * T.1 * (sideU V : Side A)) +
    hsSq ((sideU U : Side A) * T.2 * (W : Side A)) = _
  rw [right_sq,right_sq,left_sq,left_sq]
  rfl

theorem Price.rotate_cost (u : Price) : u.cost (rotate U V W T) = u.cost T := by
  simp only [cost,rotate_cell,rotate_strip,right_sq,left_sq]

theorem rotate_local : localG (rotate U V W T) = localG T := by
  unfold localG
  simp only [rotate_cell,G_rotate]
  rw [show (rotate U V W T).2 = (sideU U : Side A) * T.2 * (W : Side A) from rfl,G_rotate]

theorem rotate_full : G (wide (rotate U V W T)) = G (wide T) := by
  have h (X : Side A) (Z : BasisU (Bit × A)) :
      ((sideU U : Side A) * X * (Z : Side A)) * ((sideU U : Side A) * X * (Z : Side A))ᴴ =
      (sideU U : Side A) * (X * Xᴴ) * (sideU U : Side A)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Z : Side A),
      show (Z : Side A) * (Z : Side A)ᴴ = 1 from Z.2.2,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have he : wide (rotate U V W T) * (wide (rotate U V W T))ᴴ =
      ((sideU U : Side A) * wide T) * ((sideU U : Side A) * wide T)ᴴ := by
    rw [wide_gram]
    change ((sideU U : Side A) * T.1 * (sideU V : Side A)) * ((sideU U : Side A) * T.1 * (sideU V : Side A))ᴴ +
      ((sideU U : Side A) * T.2 * (W : Side A)) * ((sideU U : Side A) * T.2 * (W : Side A))ᴴ = _
    rw [h T.1 (sideU V),h T.2 W,conjTranspose_mul,Matrix.mul_assoc (sideU U : Side A) (wide T),← Matrix.mul_assoc (wide T),
      wide_gram,Matrix.add_mul,Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  exact (congrArg g he).trans (G_left (wide T) _ (sideU U).2.1)

theorem Price.rotate_score (u : Price) : u.score (rotate U V W T) = u.score T := by
  rw [score,gain,rotate_full,rotate_local,u.rotate_cost]
  rfl

theorem rotate_optimal {u : Price} {c : ℝ} (h : Optimal u c T) :
    Optimal u c (rotate U V W T) := by
  rw [Optimal,u.rotate_score,rotate_size]
  exact h

end StrongAdditivity.Binary
