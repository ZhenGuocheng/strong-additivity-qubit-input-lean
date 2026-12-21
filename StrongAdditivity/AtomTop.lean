import StrongAdditivity.SpectralTest

/-! # Rank-one tests for the largest eigenvalue in a compression -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {M P F : CMatrix A} {U : BasisU A} {d : A → ℝ}

theorem atom_idem (U : BasisU A) (i : A) : atom U i * atom U i = atom U i := by
  apply inFrame_inj U
  rw [inFrame_mul, atom, in_out_frame, Matrix.single_mul_single_same, one_mul]

theorem atom_trace (U : BasisU A) (i : A) : (atom U i).trace.re = 1 := by
  simpa only [trPair, Matrix.mul_one, expectation_one] using atom_test U i 1

theorem atom_eigen (he : inFrame U M = realDiag d) (i : A) :
    M * atom U i = d i • atom U i := by
  apply inFrame_inj U
  rw [inFrame_mul, inFrame_smul, atom, in_out_frame, he]
  ext j k
  by_cases hj : j = i
  · subst j
    simp [realDiag, Matrix.single_apply, Complex.real_smul]
  · simp [realDiag, Ne.symm hj]

theorem atom_range (he : inFrame U M = realDiag d) (h : P * M = M)
    (i : A) (hi : 0 < d i) : P * atom U i = atom U i := by
  have ha := congrArg (fun N => N * atom U i) h
  change P * M * atom U i = M * atom U i at ha
  rw [Matrix.mul_assoc, atom_eigen he, Matrix.mul_smul] at ha
  simpa only [inv_smul_smul₀ hi.ne'] using congrArg (fun x => (d i)⁻¹ • x) ha

omit [DecidableEq A] in
theorem trPair_support (hp : P * F = F) (hp' : F * P = F) (T : CMatrix A) :
    trPair (P * T * P) F = trPair T F := by
  rw [trPair, Matrix.mul_assoc, hp, Matrix.trace_mul_cycle, hp', trPair, Matrix.trace_mul_comm]

omit [DecidableEq A] in
theorem right_support (hp : P.IsHermitian) (hf : F.IsHermitian) (h : P * F = F) :
    F * P = F := by
  simpa only [Matrix.conjTranspose_mul, hp.eq, hf.eq] using congrArg Matrix.conjTranspose h

/-- An upper bound for every compression follows from its top rank-one test. -/
theorem compression_test (hp : P.IsHermitian) (hp' : P * P = P)
    (hm : M.IsHermitian) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → P * M * P ≤ t • (1 : CMatrix A) →
      ∀ F : CMatrix A, F.IsHermitian → F * F = F → F.trace.re = 1 →
        P * F = F → trPair M F = t → t ≤ b) :
    P * M * P ≤ b • (1 : CMatrix A) := by
  have ha : (P * M * P).IsHermitian := by
    rw [IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hp.eq, hm.eq,
      Matrix.mul_assoc]
  let V := ha.eigenvectorUnitary
  let d := ha.eigenvalues
  have he : inFrame V (P * M * P) = realDiag d := hermitian_frame ha
  apply diagonal_le_scalar V he
  intro j
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d ⟨j,Finset.mem_univ _⟩
  have hle (k) := hi k (Finset.mem_univ k)
  apply (hle j).trans
  by_cases h₀ : 0 < d i
  · have h₁ := atom_range he (P := P) (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp']) i h₀
    have hf := (nonneg_iff_posSemidef.mp (atom_nonneg V i)).isHermitian
    apply h (d i) h₀ (diagonal_le_scalar V he hle) (atom V i) hf (atom_idem V i) (atom_trace V i) h₁
    rw [← trPair_support h₁ (right_support hp hf h₁), trPair_comm, atom_test, expectation_diag V i he]
  exact (le_of_not_gt h₀).trans hb

end StrongAdditivity
