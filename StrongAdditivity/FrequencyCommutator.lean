import StrongAdditivity.FrequencyFlow

/-! # Weighted Hilbert–Schmidt commutator estimates for imaginary powers -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {L X : CMatrix A}

theorem comm_diag (a : A → ℂ) (M : CMatrix A) (i j : A) :
    commMat (diagonal a) M i j = (a i - a j) * M i j := by
  rw [commMat,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem flow_gap (hl : L.IsHermitian) (t : ℝ) (M : CMatrix A) :
    HS (commMat (flow L t) M) ≤ |t| * HS (commMat L M) := by
  let U := hl.eigenvectorUnitary
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (HS_nonneg _))
  rw [mul_pow,HS_sq,HS_sq,← mixed_sq U U,← mixed_sq U U (commMat L M),mixed_self,
    mixed_self,commMat_frame,commMat_frame]
  unfold U
  rw [flow_diag (hermitian_frame hl),hermitian_frame hl,hsSq_sum,hsSq_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [comm_diag,commMat_diag,Complex.normSq_mul,Complex.normSq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.norm_real,
    Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (wave_gap _ _ _) _

theorem power_gap (hx : X.PosDef) (t : ℝ) (M : CMatrix A) :
    HS (commMat (power X t) M * CFC.sqrt X) ≤
      (4 * (1+|t|)) * HS (commMat (CFC.sqrt X) M) := by
  let U := hx.isHermitian.eigenvectorUnitary
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (HS_nonneg _))
  rw [mul_pow,HS_sq,HS_sq,← mixed_sq U U,← mixed_sq U U (commMat (CFC.sqrt X) M),
    mixed_self,mixed_self,inFrame_mul,commMat_frame,commMat_frame]
  unfold U
  rw [power_diag hx,← halfPower_one hx,halfPower_diag hx,hsSq_sum,hsSq_sum,Finset.mul_sum]
  simp only [Real.rpow_one]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [commMat_diag]
  simp only [realDiag,Matrix.mul_diagonal,comm_diag]
  rw [mul_right_comm,Complex.normSq_mul]
  conv_rhs => rw [Complex.normSq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_real,Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (weighted_gap (hx.eigenvalues_pos i) (hx.eigenvalues_pos j) t) _

end StrongAdditivity.Frequency
