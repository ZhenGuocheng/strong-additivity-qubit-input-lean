import StrongAdditivity.TrialGram
import StrongAdditivity.CfcIntertwine
import StrongAdditivity.SpectralCut

/-! # Explicit base spectrum and trace derivative for diagonal blocks -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {d : A → ℝ} {b : ℝ}

def trialSpectrum (d : A → ℝ) (b : ℝ) : A ⊕ A → ℝ :=
  Sum.elim (fun i => (d i)^2) (fun i => b^2 * (d i)^2)

theorem trial_diagonal (d : A → ℝ) (b : ℝ) :
    trialBase (realDiag d) b = realDiag (trialSpectrum d b) := by
  rw [trialBase,realDiag_adjoint,realDiag_mul,realDiag_smul,joined_diagonal]
  simp only [trialSpectrum,sq]

omit [Fintype A] [DecidableEq A] in
theorem trial_pos (hd : ∀ i, 0 < d i) (hb : 0 < b) (i : A ⊕ A) :
    0 < trialSpectrum d b i := by
  rcases i with i|i
  · exact pow_pos (hd i) _
  · exact mul_pos (pow_pos hb _) (pow_pos (hd i) _)

theorem trial_pd (hd : ∀ i, 0 < d i) (hb : 0 < b) :
    (trialBase (realDiag d) b).PosDef := by
  rw [trial_diagonal,realDiag,Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast trial_pos hd hb i

theorem trial_trace (d : A → ℝ) (b : ℝ) :
    (trialBase (realDiag d) b).trace.re = (1+b^2) * ∑ i, (d i)^2 := by
  rw [trial_diagonal]
  simp only [realDiag,trialSpectrum,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,
    Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,Complex.add_re,Complex.re_sum,Complex.ofReal_re,
    ← Finset.mul_sum,add_mul,one_mul]

theorem trial_velocity (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) :
    gVelocity (trialBase (realDiag d) b) (trialDiff (realDiag d) Z h) =
      h^2 * ∑ i, ∑ j, (1+Real.log (b^2*(d j)^2)) * Complex.normSq (Z i j) := by
  rw [trial_diagonal,gVelocity,cfc_realDiag,Matrix.add_mul,Matrix.one_mul,Matrix.trace_add]
  simp only [Matrix.trace, Matrix.diag_apply,realDiag,Matrix.diagonal_mul,trialDiff,
    Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,Matrix.zero_apply,
    mul_zero,Finset.sum_const_zero,zero_add,Matrix.smul_apply,Complex.real_smul,
    trialSpectrum, Sum.elim_inr,Complex.add_re, Complex.re_sum,Complex.re_ofReal_mul]
  rw [Finset.sum_comm (f := fun i j => (1+Real.log (b^2*(d j)^2)) * Complex.normSq (Z i j)),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc (z : ℂ) : star z * z = ↑(Complex.normSq z) := by rw [mul_comm,Complex.star_def,Complex.mul_conj]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hc,Complex.re_sum, Complex.ofReal_re,← Finset.mul_sum]
  ring

end StrongAdditivity
