import StrongAdditivity.BandPressure

/-! # The infinitesimal phase variation on a narrow spectral band -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X P : CMatrix A} {U : BasisU A} {d : A → ℝ} {s : Finset A} {p l : ℝ}

def phaseComm (X P : CMatrix A) := Complex.I • (X * P - P * X)

omit [DecidableEq A] in
theorem phaseComm_hermitian (hx : X.IsHermitian) (hp : P.IsHermitian) :
    (phaseComm X P).IsHermitian := by
  unfold phaseComm IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hp.eq, hx.eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

theorem phaseComm_cut (he : inFrame U X = realDiag d) (hc : cut U s * P = P) :
    cut U s * phaseComm X P = phaseComm X P := by
  rw [phaseComm, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, cut_comm U s he,
    Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hc]

theorem phaseComm_entry (he : inFrame U X = realDiag d) (P : CMatrix A) (i j : A) :
    Complex.normSq (inFrame U (phaseComm X P) i j) =
    (d i - d j)^2 * Complex.normSq (inFrame U P i j) := by
  rw [phaseComm, inFrame_smul, inFrame_sub, inFrame_mul, inFrame_mul, he,
    Matrix.smul_apply, Matrix.sub_apply, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm _ (d j : ℂ), ← sub_mul, ← Complex.ofReal_sub, smul_eq_mul, map_mul,
    Complex.normSq_I, one_mul, map_mul, Complex.normSq_ofReal, sq]

theorem supported_entry (hc : cut U s * P = P) (hc' : P * cut U s = P)
    (i j : A) (h : inFrame U P i j ≠ 0) : i ∈ s ∧ j ∈ s := by
  constructor
  · by_contra hi
    apply h
    have he := congrArg (fun W => inFrame U W i j) hc.symm
    simpa only [inFrame_mul, frame_cut, realDiag, Matrix.diagonal_mul, hi, ↓reduceIte,
      Complex.ofReal_zero, zero_mul] using he
  · by_contra hj
    apply h
    have he := congrArg (fun W => inFrame U W i j) hc'.symm
    simpa only [inFrame_mul, frame_cut, realDiag, Matrix.mul_diagonal, hj, ↓reduceIte,
      Complex.ofReal_zero, mul_zero] using he

omit [Fintype A] [DecidableEq A] in
theorem InBand.narrow (h : InBand d p l s) (hp : 2/3 ≤ p) (hl : 0 < l) {i : A}
    (hi : i ∈ s) : l ≤ d i ∧ d i ≤ 3*l/2 := by
  obtain ⟨h₁,h₂⟩ := h i hi
  exact ⟨h₁,by nlinarith⟩

theorem hsSq_frame (U : BasisU A) (P : CMatrix A) : hsSq (inFrame U P) = hsSq P := by
  rw [hsSq, ← inFrame_adjoint, ← inFrame_mul, inFrame_trace, hsSq]

theorem phaseComm_bound (he : inFrame U X = realDiag d)
    (hp : 2/3 ≤ p) (hl : 0 < l) (hb : InBand d p l s)
    (hc : cut U s * P = P) (hc' : P * cut U s = P) :
    hsSq (phaseComm X P) ≤ (l/2)^2 * hsSq P := by
  rw [← hsSq_frame U (phaseComm X P), ← hsSq_frame U P, hsSq_sum, hsSq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [phaseComm_entry he]
  by_cases h : inFrame U P i j = 0
  · simp [h]
  obtain ⟨hi,hj⟩ := supported_entry hc hc' i j h
  obtain ⟨h₁,h₂⟩ := hb.narrow hp hl hi
  obtain ⟨h₃,h₄⟩ := hb.narrow hp hl hj
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  exact sq_le_sq' (by linarith) (by linarith)

end StrongAdditivity
