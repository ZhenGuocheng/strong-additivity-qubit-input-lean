import StrongAdditivity.TraceTaylor
import StrongAdditivity.EntropyProduct

/-! # A uniform bound for the entropy Hessian on a relative order interval -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X D P : CMatrix A}

omit [DecidableEq A] in
theorem swap_pair (X D R : CMatrix A) :
    trPair X (R * D * R) = trPair D (R * X * R) := by
  unfold trPair
  rw [Matrix.mul_assoc R D,← Matrix.mul_assoc X,Matrix.trace_mul_comm (X*R)]
  simp only [Matrix.mul_assoc]

theorem sandwich_relative (hp : P.IsHermitian) (hd : D.IsHermitian)
    (hl : -P ≤ D) (hu : D ≤ P) {R : CMatrix A} (hr : R.IsHermitian) :
    sandwich D R R ≤ sandwich P R R := by
  have h₁ : 0 ≤ P + D := by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hl
  have h₂ := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).mul_mul_conjTranspose_same R).nonneg
  rw [hr.eq,Matrix.mul_sub,Matrix.sub_mul] at h₂
  have h := trPair_nonneg h₁ h₂
  rw [trPair_comm,trPair_add,trPair_comm _ P,trPair_comm _ D,trPair_sub,trPair_sub,
    swap_pair P D R] at h
  rw [sandwich,sandwich,hp.eq,hd.eq]
  linarith

theorem logForm_base (hx : X.PosDef) : logForm X X = X.trace.re := by
  rw [logForm,dite_eq_left hx,gHessian,trace_re_frame hx.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hp := hx.eigenvalues_pos i
    rw [hermitian_frame hx.isHermitian,realDiag, Matrix.diagonal_apply_eq,
      Complex.normSq_ofReal,dslope_same,(Real.hasDerivAt_log hp.ne').deriv]
    field_simp
  · intro j _ hj
    rw [hermitian_frame hx.isHermitian,realDiag, Matrix.diagonal_apply_ne _ hj.symm]
    simp
  · simp

theorem logForm_relative (hx : X.PosDef) (hd : D.IsHermitian)
    {r : ℝ} (hl : -(r • X) ≤ D) (hu : D ≤ r • X) :
    logForm X D ≤ r^2 * X.trace.re := by
  rw [← logForm_base hx, ← logForm_smul hx]
  apply (avg_sandwich hx D).mono (avg_sandwich hx (r • X))
  intro t ht
  exact sandwich_relative (by simp [Matrix.IsHermitian,hx.isHermitian.eq])
    hd hl hu (logRes_pd hx ht).isHermitian

end StrongAdditivity
