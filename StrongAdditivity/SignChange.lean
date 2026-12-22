import StrongAdditivity.BinaryPolar

/-! # Coordinate signs preserving a diagonal polar factor -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


variable {A : Type} [Fintype A] [DecidableEq A]

def signAt (a i : A) : ℂ := if i = a then 1 else -1

omit [Fintype A] in
theorem star_sign (a i : A) : star (signAt a i) = signAt a i := by
  by_cases h : i = a <;> simp [signAt,h]

def flipAt (a : A) : BasisU A := ⟨diagonal (signAt a),by
  rw [Unitary.mem_iff]
  have he : (diagonal (signAt a))ᴴ = diagonal (signAt a) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact star_sign _ _
  have hs : diagonal (signAt a) * diagonal (signAt a) = (1 : CMatrix A) := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = a <;> simp [signAt,hi]
  change (diagonal (signAt a))ᴴ * _ = 1 ∧ _ * (diagonal (signAt a))ᴴ = 1
  rw [he,hs]
  exact ⟨rfl,rfl⟩⟩

theorem Aligned.flip {T : Grid A} {P : Cell → BasisU A} (h : Aligned T P) (a : A) :
    Aligned (conjugate (flipAt a) T) P := by
  let V := flipAt a
  constructor
  · let U := fun _ : Bit => V
    change (onSide (fun i => star (U i)) * T.2 * onSide U).PosSemidef
    rw [← side_adj]
    exact h.aux.conjTranspose_mul_mul_same _
  · intro p
    have he : (V : CMatrix A) * (P p : CMatrix A) = (P p : CMatrix A) * (V : CMatrix A) := by
      obtain ⟨d,hd⟩ := h.diag p
      rw [hd]
      change diagonal (signAt a) * diagonal d = diagonal d * diagonal (signAt a)
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
      congr 1
      exact funext fun i => mul_comm _ _
    rw [conjugate,rotate_cell]
    change ((V : CMatrix A)ᴴ * cell T.1 p * (V : CMatrix A) * (P p : CMatrix A)).PosSemidef
    rw [Matrix.mul_assoc _ (V : CMatrix A),he]
    simpa only [Matrix.mul_assoc] using (h.pos p).conjTranspose_mul_mul_same (V : CMatrix A)
  · exact h.diag

def cut (a : A) (X : Side A) :=
  X + onSide (fun _ => star (flipAt a)) * X * onSide (fun _ => flipAt a)

theorem cut_entry (a : A) (X : Side A) (p : Cell) (i j : A) :
    cell (cut a X) p i j = (1 + signAt a i * signAt a j) * cell X p i j := by
  let V := flipAt a
  change cell X p i j + cell (onSide (fun _ => star V) * X * onSide (fun _ => V)) p i j = _
  rw [cell_right,cell_left]
  change cell X p i j + ((diagonal (signAt a))ᴴ * cell X p * diagonal (signAt a)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul]
  change cell X p i j + star (signAt a i) * cell X p i j * signAt a j = _
  rw [star_sign]
  ring

def Cleared (s : Finset A) (X : Side A) : Prop :=
  ∀ p : Cell, ∀ i ∈ s, ∀ j, i ≠ j → cell X p i j = 0

theorem Cleared.step {s : Finset A} {X : Side A} (h : Cleared s X) (a : A) :
    Cleared (insert a s) (cut a X) := by
  intro p i hi j hij
  rw [cut_entry]
  rcases Finset.mem_insert.mp hi with rfl|hi
  · simp [signAt,Ne.symm hij]
  · rw [h p i hi j hij,mul_zero]

end StrongAdditivity.Binary
