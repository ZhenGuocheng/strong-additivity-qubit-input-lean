import StrongAdditivity.PrivateProjection
import StrongAdditivity.SVDBasis

/-! # The coefficient spaces of the compact singular value decompositions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

def slot (A : I → Type) [∀ i, DecidableEq (A i)] (i : I) : Matrix (Σ j, A j) (A i) ℂ :=
  Matrix.of fun x y => if x = ⟨i,y⟩ then 1 else 0

omit [Fintype B] in
theorem select (T : Matrix B (Σ j, A j) ℂ) (i : I) (x : B) (y : A i) :
    (T * slot A i) x y = T x ⟨i,y⟩ := by
  simp [Matrix.mul_apply,slot]

theorem slot_isometry (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (i : I) : (slot A i)ᴴ * slot A i = 1 := by
  ext x y
  rw [select,Matrix.conjTranspose_apply]
  simp [slot,Matrix.one_apply,eq_comm]

theorem slot_disjoint {i j : I} (h : i ≠ j) : (slot A i)ᴴ * slot A j = 0 := by
  ext x y
  rw [select,Matrix.conjTranspose_apply]
  simp [slot,Ne.symm h]

def plain (L : ∀ i, Matrix B (A i) ℂ) : Matrix B (Σ i, A i) ℂ :=
  Matrix.of fun b x => L x.1 b x.2

def frame (a : ℝ) (L : ∀ i, Matrix B (A i) ℂ) :
    Matrix (Option I × B) (Σ i, A i) ℂ :=
  Matrix.of fun x y => flagVector a y.1 x.1 * L y.1 x.2 y.2

omit [Fintype B] in
theorem entry (a : ℝ) (L : ∀ i, Matrix B (A i) ℂ) (i : I) (b : Option I × B) (x : A i) :
    (frame a L * slot A i) b x = flagVector a i b.1 * L i b.2 x := by
  rw [select]
  rfl

end CoefficientFrame

end StrongAdditivity
