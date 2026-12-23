import StrongAdditivity.KernelFill
import StrongAdditivity.KernelTail
import StrongAdditivity.GramSandwich

/-! # A weighted logarithm bound with no least eigenvalue in the constant -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {F : CMatrix A} {k : ℝ}

theorem patch_scalar {x : ℝ} (hx : 0 ≤ x) (hk : x ≤ k) :
    Real.log (x+nullWeight x) * x * Real.log (x+nullWeight x) ≤ 8*(1+k^2) := by
  rcases hx.eq_or_lt with he|he
  · rw [← he,mul_zero,zero_mul]
    positivity
  rw [nullWeight,ite_eq_right he.ne',add_zero]
  have h := (sq_le_exp_half (Real.log x)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (half_le_self (abs_nonneg _))) (by norm_num))
  have ht := mul_le_mul_of_nonneg_right h hx
  rcases le_total 1 x with h₁|h₁
  · rw [abs_of_nonneg (Real.log_nonneg h₁),Real.exp_log he] at ht
    nlinarith [pow_le_pow_left₀ hx hk 2]
  rw [abs_of_nonpos (Real.log_nonpos hx h₁),Real.exp_neg,Real.exp_log he,mul_assoc,
    inv_mul_cancel₀ he.ne'] at ht
  nlinarith [sq_nonneg k]

theorem log_trace (hf : F.PosSemidef) (ht : F.trace.re ≤ k) :
    let L := cfc Real.log (F+patch F)
    (L*F*Lᴴ).trace.re ≤ Fintype.card A * (8*(1+k^2)) := by
  dsimp only
  let U := hf.isHermitian.eigenvectorUnitary
  let d := hf.isHermitian.eigenvalues
  let g := fun i => d i + nullWeight (d i)
  have hd := hermitian_frame hf.isHermitian
  have hh (i) : d i ≤ k := by
    apply le_trans _ ht
    rw [← inFrame_trace U,hd,realDiag,Matrix.trace_diagonal,Complex.re_sum]
    simpa only [Complex.ofReal_re] using (Finset.single_le_sum
      (s := Finset.univ) (fun j _ => hf.eigenvalues_nonneg j) (Finset.mem_univ i))
  have he : inFrame U (F + patch F) = realDiag g := by
    rw [inFrame_add,patch,hd,frame_cfc hd]
    ext i j
    by_cases h : i = j <;> simp [h,realDiag,g,d]
  rw [← inFrame_trace U,inFrame_mul,inFrame_mul,inFrame_adjoint,frame_cfc he,hd,
    realDiag_adjoint,realDiag_mul,realDiag_mul,realDiag,Matrix.trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => patch_scalar (hf.eigenvalues_nonneg i) (hh i))

theorem log_coeff (hf : F.PosSemidef) (ht : F.trace.re ≤ k)
    {K : Matrix A B ℂ} (hk : K*Kᴴ ≤ F) :
    HS (cfc Real.log (F+patch F) * K) ≤ √(Fintype.card A * (8*(1+k^2))) := by
  apply Real.le_sqrt_of_sq_le
  rw [HS_sq,hsSq,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ K]
  exact (trace_mono_re (conj_mono' hk _)).trans (log_trace hf ht)

end StrongAdditivity.RelativeLog
