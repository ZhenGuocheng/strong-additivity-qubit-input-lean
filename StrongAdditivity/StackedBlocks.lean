import StrongAdditivity.FrequencyScalar
import StrongAdditivity.DirectSum
import StrongAdditivity.CfcIntertwine

/-! # Logarithms on the direct sum of coefficient blocks -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

def stack {I A B : Type} (P : I → Matrix A B ℂ) : Matrix A (B × I) ℂ :=
  of fun a z => P z.2 a z.1

variable {I A B C : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  [Fintype C]

omit [Fintype A] [Fintype C] in
theorem stack_block (P : I → Matrix A B ℂ) (Y : I → Matrix B C ℂ) :
    stack P * blockDiagonal Y = stack (fun i => P i * Y i) := by
  ext a z
  simp [Matrix.mul_apply,stack,blockDiagonal_apply,Fintype.sum_prod_type,
    mul_ite,Finset.sum_ite_eq']

omit [DecidableEq I] [Fintype A] [Fintype C] in
theorem stack_product (P : I → Matrix A B ℂ) (Q : I → Matrix C B ℂ) :
    stack P * (stack Q)ᴴ = ∑ i, P i * (Q i)ᴴ := by
  ext a c
  simp only [Matrix.mul_apply,stack,Matrix.of_apply,conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]
  rw [Finset.sum_comm]

def slit (A : Type) [DecidableEq A] (i : I) : Matrix A (A × I) ℂ :=
  stack (fun j => if j = i then 1 else 0)

variable [DecidableEq A]

omit [Fintype B] in
theorem slit_eval (i : I) (M : Matrix (A × I) B ℂ) (a : A) (b : B) :
    (slit A i * M) a b = M (a,i) b := by
  simp [slit,stack,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    ite_mul,Matrix.ite_apply]

theorem slit_comm (i : I) (Y : I → CMatrix A) :
    slit A i * blockDiagonal Y = Y i * slit A i := by
  rw [slit,stack_block]
  ext a z
  rcases z with ⟨b,j⟩
  by_cases hj : j = i
  · subst j
    simp [stack,Matrix.mul_apply,Matrix.one_apply]
  simp [stack,Matrix.mul_apply,hj]

theorem cfc_blocks (Y : I → CMatrix A) (h : ∀ i, (Y i).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal Y) = blockDiagonal (fun i => cfc f (Y i)) := by
  ext ⟨a,i⟩ z
  have he := cfc_intertwines (h i) (blockDiagonal_isHermitian Y h)
    (slit_comm i Y).symm f
  rw [← slit_eval i (cfc f (blockDiagonal Y)) a z,← he,← slit_comm i (fun j => cfc f (Y j)),slit_eval]

end StrongAdditivity.Imaginary
