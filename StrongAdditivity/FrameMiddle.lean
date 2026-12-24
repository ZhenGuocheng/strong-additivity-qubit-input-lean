import StrongAdditivity.FlagFloor

/-! # Multiplication in the middle block and cancellation of singular values -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

theorem fill_mul (Δ Γ : ∀ i, CMatrix (A i)) (i : I) :
    fill A Δ i * fill A Γ i = fill A (fun j => Δ j * Γ j) i := by
  conv_lhs => rhs; rw [fill]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cut,Matrix.mul_assoc _ (Δ i),fill]

theorem fill_other (Δ Γ : ∀ i, CMatrix (A i)) {i j : I} (h : i ≠ j) :
    fill A Δ i * fill A Γ j = 0 := by
  conv_lhs => rhs; rw [fill]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cut_other Δ h,Matrix.zero_mul,Matrix.zero_mul]

omit [Fintype E] in
theorem middle_mul [Fintype F] (Δ Γ : ∀ i, CMatrix (A i))
    (Y : I → Matrix D F ℂ) (Z : I → Matrix F E ℂ) :
    middle Δ Y * middle Γ Z = middle (fun i => Δ i * Γ i) (fun i => Y i * Z i) := by
  simp only [middle,combine_tensor,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_kronecker_mul,fill_mul]
  · intro j _ h
    rw [← Matrix.mul_kronecker_mul,fill_other Δ Γ (Ne.symm h),Matrix.zero_kronecker]
  · simp

theorem sum_fill (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    (∑ i, fill A (fun _ => 1) i) = (1 : CMatrix (Σ i, A i)) := by
  ext x ⟨i,y⟩
  refine (select (∑ j, fill A (fun _ => 1) j) i x y).symm.trans ?_
  refine Eq.trans ?_ (select (1:CMatrix (Σ i, A i)) i x y)
  rw [Matrix.one_mul,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [cut,Matrix.mul_one]
  · exact fun j _ h => cut_other _ h
  · simp

theorem middle_one (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (F : Type) [DecidableEq F] :
    middle (A := A) (fun _ => 1) (fun _ => (1:CMatrix F)) = 1 := by
  rw [middle,combine_tensor]
  have h := Matrix.one_kronecker_one (α := ℂ) (m := (Σ i, A i)) (n := F)
  refine Eq.trans ?_ h
  conv_rhs => lhs; rw [← sum_fill A]
  ext x y
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

theorem middle_inverse [Fintype F] [DecidableEq F]
    (Δ Γ : ∀ i, CMatrix (A i)) (Y Z : I → CMatrix F)
    (hc : ∀ i, Γ i * Δ i = 1) (hx : ∀ i, Z i * Y i = 1) :
    middle Γ Z * middle Δ Y = 1 := by
  rw [middle_mul,show (fun i => Γ i * Δ i) = fun _ => 1 from funext hc,
    show (fun i => Z i * Y i) = fun _ => 1 from funext hx,middle_one]

end CoefficientFrame

end StrongAdditivity
