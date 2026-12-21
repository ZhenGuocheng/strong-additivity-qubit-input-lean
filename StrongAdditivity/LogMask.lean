import StrongAdditivity.MaskNorm
import StrongAdditivity.LogBin

/-! # A bounded Schur multiplier equal to the log difference on nearby bins -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {t : ℝ}

def bandPart (t : ℝ) (x y : A → ℝ) (k : ℤ) (M : CMatrix A) :=
  binMask (fun i => logBin t (x i)) (fun j => logBin t (y j) + k) M

def logPart (t : ℝ) (x y : A → ℝ) (k : ℤ) (M : CMatrix A) : CMatrix A :=
  Matrix.of fun i j => if logBin t (x i) = logBin t (y j) + k then
    ((x i - y j : ℝ) : ℂ) * M i j else 0

def logMask (t : ℝ) (x y : A → ℝ) (M : CMatrix A) : CMatrix A :=
  Matrix.of fun i j => if |logBin t (x i) - logBin t (y j)| ≤ 1 then
    ((x i - y j : ℝ) : ℂ) * M i j else 0

variable (x y : A → ℝ) (M : CMatrix A)

theorem logPart_eq (k : ℤ) :
    logPart t x y k M =
      realDiag (fun i => remainderBin t (x i)) * bandPart t x y k M -
      bandPart t x y k M * realDiag (fun j => remainderBin t (y j)) +
      ((k : ℝ) * t) • bandPart t x y k M := by
  ext i j
  by_cases h : logBin t (x i) = logBin t (y j) + k
  · simp only [logPart,bandPart,binMask,realDiag,Matrix.of_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,h,↓reduceIte,
      Matrix.smul_apply,Complex.real_smul,remainderBin]
    push_cast
    ring
  · simp [logPart,bandPart,binMask,realDiag,h]

theorem logPart_norm (ht : 0 < t) (k : ℤ) (hk : |(k : ℝ)| ≤ 1) :
    ‖logPart t x y k M‖ ≤ 3 * t * ‖M‖ := by
  have hb : ‖bandPart t x y k M‖ ≤ ‖M‖ := binMask_norm _ _ _
  rw [logPart_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  have he (a : A → ℝ) : ‖realDiag (fun i => remainderBin t (a i))‖ ≤ t :=
    realDiag_norm ht.le fun _ => remainderBin_abs ht _
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (he x) hb (norm_nonneg _) ht.le))
    ((norm_mul_le _ _).trans (mul_le_mul hb (he y) (norm_nonneg _) (norm_nonneg _)))))
    (mul_le_mul (mul_le_mul_of_nonneg_right hk ht.le) hb (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

omit [Fintype A] [DecidableEq A] in
theorem logMask_parts :
    logMask t x y M = logPart t x y (-1) M + logPart t x y 0 M + logPart t x y 1 M := by
  ext i j
  simp only [logMask,logPart,Matrix.of_apply,Matrix.add_apply,abs_le]
  split_ifs <;> first | omega | simp

theorem logMask_norm (ht : 0 < t) : ‖logMask t x y M‖ ≤ 9 * t * ‖M‖ := by
  rw [logMask_parts]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (logPart_norm x y M ht (-1) (by norm_num)) (logPart_norm x y M ht 0 (by norm_num))))
    (logPart_norm x y M ht 1 (by norm_num))).trans_eq ?_)
  ring

end StrongAdditivity
