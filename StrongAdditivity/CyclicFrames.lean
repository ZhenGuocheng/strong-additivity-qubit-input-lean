import StrongAdditivity.UniformFrame
import StrongAdditivity.Expansion
import StrongAdditivity.SVDGrams

/-! # Cyclic packing of a Schmidt spectrum in a uniform register -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {d : ℕ} [NeZero d]

def shift (e : I ↪ Fin d) (k : Fin d) : ReferenceIsometry I (Fin d) :=
  selectColumns 1 ⟨fun i => e i + k, fun _ _ h => e.injective (add_right_cancel h)⟩

omit [NeZero d] in
theorem shift_entry (e : I ↪ Fin d) (k a : Fin d) (i : I) :
    (shift e k).matrix a i = if a = e i + k then 1 else 0 :=
  Matrix.one_apply

theorem shift_sum (e : I ↪ Fin d) (i : I) (a b : Fin d) :
    ∑ k, (shift e k).matrix b i * star ((shift e k).matrix a i) =
      (1 : CMatrix (Fin d)) a b := by
  rw [Finset.sum_eq_single (b - e i)]
  · simp [shift_entry,Matrix.one_apply]
  · intro k _ h
    have hn : b ≠ e i + k := fun he => h (by rw [he,add_comm,add_sub_cancel_right])
    simp [shift_entry,hn]
  simp

/-- Each Schmidt weight visits each output coordinate once. -/
theorem shift_average (e : I ↪ Fin d) (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∑ k, equalLaw (Fin d) k •
      ((shift e k).matrix * realDiag p * (shift e k).matrixᴴ)ᵀ =
      (State.maximallyMixed (Fin d)).matrix := by
  ext a b
  have hterm (k : Fin d) :
      ((shift e k).matrix * realDiag p * (shift e k).matrixᴴ) b a =
        ∑ i, (shift e k).matrix b i * (p i : ℂ) * star ((shift e k).matrix a i) := by
    rw [Matrix.mul_apply]
    simp only [realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,equalLaw_apply,
    Matrix.transpose_apply,hterm,State.maximallyMixed,smul_eq_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  calc
    _ = ∑ i, (p i : ℂ) * (1 : CMatrix (Fin d)) a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← shift_sum e i,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [← Finset.sum_mul,← Complex.ofReal_sum,hp,Complex.ofReal_one,one_mul]

end Preparation

end StrongAdditivity
