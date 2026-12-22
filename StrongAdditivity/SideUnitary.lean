import StrongAdditivity.BinaryGrid
import StrongAdditivity.Polar
import StrongAdditivity.UnitarySpectrum

/-! # Block diagonal changes of basis -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def onSide (U : Bit → BasisU A) : Side A :=
  Matrix.of fun p q => if p.1 = q.1 then (U p.1 : CMatrix A) p.2 q.2 else 0

omit [DecidableEq B] [Fintype B] in
theorem side_left (U : Bit → BasisU A) (X : Matrix (Bit × A) B ℂ) (i : Bit) :
    strip (onSide U * X) i = (U i : CMatrix A) * strip X i := by
  ext a b
  simp [strip,Matrix.mul_apply,onSide,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel]

theorem cell_left (U : Bit → BasisU A) (X : Side A) (p : Cell) :
    cell (onSide U * X) p = (U p.1 : CMatrix A) * cell X p := by
  ext a b
  exact congrArg (fun M => M a (p.2,b)) (side_left U X p.1)

theorem cell_right (U : Bit → BasisU A) (X : Side A) (p : Cell) :
    cell (X * onSide U) p = cell X p * (U p.2 : CMatrix A) := by
  ext a b
  simp [cell,Matrix.mul_apply,onSide,Fintype.sum_prod_type,mul_ite,Finset.sum_ite_irrel]

theorem side_adj (U : Bit → BasisU A) :
    (onSide U)ᴴ = onSide (fun i => star (U i)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    simp only [onSide,conjTranspose_apply,of_apply,ite_true]
    rfl
  · simp [onSide,h,Ne.symm h]

theorem side_mul (U V : Bit → BasisU A) :
    onSide U * onSide V = onSide (fun i => U i * V i) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he := congrArg (fun M => M a b) (cell_left U (onSide V) (i,j))
  change (onSide U * onSide V) (i,a) (j,b) = _ at he
  rw [he]
  by_cases h : i = j
  · subst j
    simp [cell,onSide,Matrix.mul_apply]
  · simp [cell,onSide,Matrix.mul_apply,h]

theorem side_one : onSide (fun _ => (1 : BasisU A)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j; simp [onSide,Matrix.one_apply]
  · simp [onSide,h,Matrix.one_apply]

def sideU (U : Bit → BasisU A) : BasisU (Bit × A) :=
  ⟨onSide U, by
    rw [Unitary.mem_iff]
    change (onSide U)ᴴ * onSide U = 1 ∧ onSide U * (onSide U)ᴴ = 1
    simp only [side_adj,side_mul,Unitary.star_mul_self,Unitary.mul_star_self,side_one,and_self]⟩

omit [DecidableEq A] [Fintype A] [DecidableEq B] in
theorem strip_mul (X : Matrix (Bit × A) B ℂ) (Y : CMatrix B) (i : Bit) :
    strip (X * Y) i = strip X i * Y := rfl

omit [DecidableEq B] in
theorem left_sq (X : Matrix A B ℂ) (U : BasisU A) :
    hsSq ((U : CMatrix A) * X) = hsSq X := by
  rw [hsSq,hsSq,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc X,
    Matrix.trace_mul_comm,Matrix.mul_assoc,show (U : CMatrix A)ᴴ * (U : CMatrix A) = 1 from U.2.1,Matrix.mul_one]

omit [DecidableEq A] in
theorem right_sq (X : Matrix A B ℂ) (U : BasisU B) :
    hsSq (X * (U : CMatrix B)) = hsSq X := by
  rw [hsSq,hsSq,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U : CMatrix B),
    show (U : CMatrix B) * (U : CMatrix B)ᴴ = 1 from U.2.2,Matrix.one_mul]

theorem G_rotate (X : Matrix A B ℂ) (U : BasisU A) (V : BasisU B) :
    G ((U : CMatrix A) * X * (V : CMatrix B)) = G X := by
  rw [G_right _ _ V.2.2,G_left _ _ U.2.1]

end StrongAdditivity.Binary
