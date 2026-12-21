import StrongAdditivity.TrialSpectrum
import StrongAdditivity.HessianRelative

/-! # The two off-diagonal contributions to the second derivative -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

theorem dslope_log_symm (x y : ℝ) : dslope Real.log x y = dslope Real.log y x := by
  by_cases h : x = y
  · rw [h]
  rw [dslope_of_ne _ (Ne.symm h),dslope_of_ne _ h,slope_comm]

variable {A : Type} [Fintype A] [DecidableEq A] {d : A → ℝ} {b : ℝ}

theorem cross_hessian (f : A ⊕ A → ℝ) (W H : CMatrix A) :
    gHessian 1 f (fromBlocks 0 W Wᴴ H) - gHessian 1 f (fromBlocks 0 0 0 H) =
      2 * ∑ i, ∑ j, dslope Real.log (f (.inr j)) (f (.inl i)) * Complex.normSq (W i j) := by
  have he : (∑ i, ∑ j, dslope Real.log (f (.inl j)) (f (.inr i)) * Complex.normSq (W j i)) =
      ∑ i, ∑ j, dslope Real.log (f (.inr j)) (f (.inl i)) * Complex.normSq (W i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [dslope_log_symm]
  simp only [gHessian,identity_frame,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.conjTranspose_apply,
    Complex.star_def, Complex.normSq_conj,map_zero, mul_zero,Finset.sum_const_zero,
    zero_add,Finset.sum_add_distrib]
  rw [he]
  ring

def dividedGain (d : A → ℝ) (Z : CMatrix A) (b : ℝ) : ℝ :=
  ∑ i, ∑ j, ((d i)^2 * dslope Real.log (b^2*(d j)^2) ((d i)^2)) * Complex.normSq (Z i j)

theorem trial_hessian (hd : ∀ i, 0 < d i) (hb : 0 < b) (Z : CMatrix A) (h : ℝ) :
    logForm (trialBase (realDiag d) b) (trialDiff (realDiag d) Z h) -
      logForm (trialBase (realDiag d) b) (trialSquare Z h) =
      2 * (h^2 * dividedGain d Z b) := by
  have h₁ := logForm_frame (trial_pd hd hb)
    ((identity_frame _).trans (trial_diagonal d b)) (trial_pos hd hb)
  have he : (h • ((realDiag d)ᴴ * Z))ᴴ = h • (Zᴴ * realDiag d) := by
    rw [conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [h₁,h₁,trialDiff,← he,trialSquare,cross_hessian,dividedGain]
  apply congrArg ((2:ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realDiag_adjoint]
  simp only [trialSpectrum, Sum.elim_inl,Sum.elim_inr,realDiag,
    Matrix.smul_apply,Complex.real_smul, Matrix.diagonal_mul,map_mul,Complex.normSq_ofReal]
  ring

end StrongAdditivity
