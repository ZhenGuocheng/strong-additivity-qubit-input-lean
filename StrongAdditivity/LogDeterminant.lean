import StrongAdditivity.EntropyIntegral
import StrongAdditivity.DeterminantShift

/-! # The matrix log-determinant integral at equal trace -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A}
    {U : BasisU A} {d : A → ℝ} {t : ℝ}

theorem kernel_diag (he : inFrame U X = realDiag d) (hd : ∀ i, 0 ≤ d i) (ht : 0 < t) :
    matrixKernel X t = ∑ i, logKernel (d i) t := by
  have h (i) : Real.log (1+d i/t) = Real.log (t+d i) - Real.log t := by
    rw [← Real.log_div (add_pos_of_pos_of_nonneg ht (hd i)).ne' ht.ne',add_div,div_self ht.ne']
  rw [matrixKernel,diag_trace he,det_shift he,Real.log_prod
    (fun i _ => (add_pos_of_pos_of_nonneg ht (hd i)).ne')]
  simp only [logKernel,h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_div]

theorem logdet_integral (hx : 0 ≤ X) :
    IntegrableOn (matrixKernel X) (Ioi 0) ∧
    g X = X.trace.re + ∫ t in Ioi 0, matrixKernel X t := by
  have h := nonneg_iff_posSemidef.mp hx
  let d := h.isHermitian.eigenvalues
  have hd (i) : 0 ≤ d i := h.eigenvalues_nonneg i
  have hf := hermitian_frame h.isHermitian
  have he : matrixKernel X =ᵐ[volume.restrict (Ioi 0)]
      (fun t => ∑ i, logKernel (d i) t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kernel_diag hf hd ht
  have hi (i : A) (_ : i ∈ Finset.univ) := (xlogx (hd i)).1
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [g,diag_trace (frame_cfc hf phi),diag_trace hf,integral_congr_ae he,
    integral_finsetSum _ hi,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (xlogx (hd i)).2

def detRatioLog (X Y : CMatrix A) (t : ℝ) :=
  Real.log ((Y + t • (1 : CMatrix A)).det.re / (X + t • (1 : CMatrix A)).det.re)

theorem det_ratio (hx : 0 ≤ X) (hy : 0 ≤ Y) (htr : X.trace.re = Y.trace.re) :
    IntegrableOn (detRatioLog X Y) (Ioi 0) ∧ g X - g Y = ∫ t in Ioi 0, detRatioLog X Y t := by
  have he : detRatioLog X Y =ᵐ[volume.restrict (Ioi 0)] matrixKernel X - matrixKernel Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [detRatioLog,Real.log_div (det_shift_pos hy ht).ne' (det_shift_pos hx ht).ne',
      Pi.sub_apply,matrixKernel,matrixKernel,htr]
    ring
  obtain ⟨hi,hf⟩ := logdet_integral hx
  obtain ⟨hj,hg⟩ := logdet_integral hy
  refine ⟨(hi.sub hj).congr he.symm,?_⟩
  rw [hf,hg,htr,integral_congr_ae he]
  simp only [Pi.sub_apply]
  rw [integral_sub hi hj]
  ring

end Six

end StrongAdditivity
