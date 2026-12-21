import StrongAdditivity.TrialExpansion

/-! # The unperturbed two-copy value -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {D F I : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I]

theorem SVDBasis.entropy {V : Matrix D F ℂ} (s : SVDBasis V) :
    G V = ∑ i, phi ((s.d i)^2) := by
  have h := G_isometries (realDiag s.d) s.L s.R
  rw [← s.eqn] at h
  rw [h,G,realDiag_adjoint,realDiag_mul]
  simpa only [sq,realDiag] using g_diagonal (fun i => s.d i * s.d i)

theorem twoCopy_zero (V Z : Matrix D F ℂ) (b : ℝ) :
    G (twoCopy V Z b 0) = (1+b^2) * G V + phi (b^2) * hsSq V := by
  obtain ⟨s⟩ := svd_exists V
  have hz : RelativeGram V 0 0 := by constructor <;> simp
  have he : twoCopy V Z b 0 = twoCopy V 0 b 0 := by simp [twoCopy]
  rw [he,s.compress_trial hz,← G_adj,G,conjTranspose_conjTranspose,trial_gram_zero,
    trial_diagonal,realDiag,g_diagonal,Fintype.sum_sum_type,s.entropy, s.trace_vals]
  simp only [trialSpectrum, Sum.elim_inl,Sum.elim_inr,phi_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,SVDBasis.vals]
  ring

def trialTuple (Y Z : I → Matrix D F ℂ) (b h : ℝ) (i : I) := twoCopy (Y i) (Z i) b h

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem tupleMass_trial (Y Z : I → Matrix D F ℂ) (b h : ℝ) :
    tupleMass (trialTuple Y Z b h) = (1+b^2)*tupleMass Y + h^2*tupleMass Z := by
  simp only [tupleMass_eq,HS_sq,trialTuple,hsSq_twoCopy,Finset.sum_add_distrib,Finset.mul_sum]

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem cost_trial (C : CMatrix I) (Y Z : I → Matrix D F ℂ) (b h : ℝ) :
    (blockCost C (trialTuple Y Z b h)).re =
      (1+b^2)*(blockCost C Y).re + h^2*(blockCost C Z).re := by
  simp only [blockCost,trialTuple,hsInner_twoCopy,mul_add,Finset.sum_add_distrib,
    Complex.add_re,Complex.re_sum,Finset.mul_sum]
  congr 1 <;>
    (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
     rw [mul_left_comm, Complex.re_ofReal_mul])

end StrongAdditivity
