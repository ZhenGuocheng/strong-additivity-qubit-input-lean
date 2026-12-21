import StrongAdditivity.PhaseComm
import StrongAdditivity.AtomTop

/-! # Quadratic terms for variations supported on a band -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X P Z T : CMatrix A} {U : BasisU A} {d : A → ℝ} {s : Finset A} {p l t : ℝ}

theorem cut_range_pair (he : inFrame U X = realDiag d) {a b : ℝ}
    (h : ∀ i ∈ s, a ≤ d i ∧ d i ≤ b) :
    a • cut U s ≤ cut U s * X * cut U s ∧ cut U s * X * cut U s ≤ b • cut U s := by
  rw [← inFrame_mono_iff U, ← inFrame_mono_iff U (X := cut U s * X * cut U s),
    cut_compress U s he, inFrame_smul, inFrame_smul, frame_cut, realDiag_smul, realDiag_smul]
  constructor
  · apply realDiag_mono
    intro i
    split
    next hi => simpa using (h i hi).1
    next => simp
  · apply realDiag_mono
    intro i
    split
    next hi => simpa using (h i hi).2
    next => simp

theorem supported_conj (hc : cut U s * P = P) (hf : P.IsHermitian) (X : CMatrix A) :
    P * (cut U s * X * cut U s) * P = P * X * P := by
  have hc' := right_support (cut_adjoint U s) hf hc
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc', Matrix.mul_assoc, hc]

theorem supported_band (he : inFrame U X = realDiag d) {a b : ℝ}
    (h : ∀ i ∈ s, a ≤ d i ∧ d i ≤ b) (hc : cut U s * P = P) (hf : P.IsHermitian) :
    a • (P * P) ≤ P * X * P ∧ P * X * P ≤ b • (P * P) := by
  obtain ⟨h₁,h₂⟩ := cut_range_pair he h
  have h₃ := conj_mono h₁ P
  have h₄ := conj_mono h₂ P
  rw [hf.eq, supported_conj hc hf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc P (cut U s), hc] at h₃ h₄
  exact ⟨h₃,h₄⟩

theorem supported_inverse (hx : X.PosDef) (he : inFrame U X = realDiag d)
    (hd : ∀ i, 0 < d i) (hl : 0 < l) (hb : InBand d p l s)
    (hc : cut U s * Z = Z) (hz : Z.IsHermitian) :
    Z * X⁻¹ * Z ≤ l⁻¹ • (Z * Z) := by
  have ha (i : A) (hi : i ∈ s) : 0 ≤ (d i)⁻¹ ∧ (d i)⁻¹ ≤ l⁻¹ :=
    ⟨(inv_pos.mpr (hd i)).le, inv_anti₀ hl (hb i hi).1⟩
  exact (supported_band (frame_inverse hx he hd) ha hc hz).2

theorem trPair_compressed (ht : cut U s * T * cut U s ≤ t • (1 : CMatrix A))
    (hz : Z.IsHermitian) (hc : cut U s * Z = Z) :
    trPair T (Z * Z) ≤ t * hsSq Z := by
  have hp : 0 ≤ Z * Z := by simpa only [hz.eq] using (posSemidef_self_mul_conjTranspose Z).nonneg
  have hl : cut U s * (Z * Z) = Z * Z := by rw [← Matrix.mul_assoc, hc]
  have hr : Z * Z * cut U s = Z * Z := by
    rw [Matrix.mul_assoc, right_support (cut_adjoint U s) hz hc]
  rw [← trPair_support hl hr T, trPair_comm]
  apply (trPair_mono hp ht).trans_eq
  rw [trPair_smul, trPair, Matrix.mul_one, hsSq, hz.eq]

theorem quadratic_loss (hx : X.PosDef) (he : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i)
    (hp : 2/3 ≤ p) (hl : 0 < l) (hb : InBand d p l s)
    (hf : P.IsHermitian) (hc : cut U s * P = P) (ht : 0 ≤ T) (ht' : 0 ≤ t)
    (hu : cut U s * T * cut U s ≤ t • (1 : CMatrix A)) :
    trPair T (phaseComm X P * X⁻¹ * phaseComm X P) ≤ t * (l/4) * hsSq P := by
  have hz := phaseComm_hermitian hx.isHermitian hf
  have hc' := phaseComm_cut he hc
  apply (trPair_mono ht (supported_inverse hx he hd hl hb hc' hz)).trans
  rw [trPair_smul]
  refine (mul_le_mul_of_nonneg_left (trPair_compressed hu hz hc') (by positivity)).trans ?_
  have ha := phaseComm_bound he hp hl hb hc (right_support (cut_adjoint U s) hf hc)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha ht') (by positivity)).trans_eq ?_
  field_simp
  ring

end StrongAdditivity
