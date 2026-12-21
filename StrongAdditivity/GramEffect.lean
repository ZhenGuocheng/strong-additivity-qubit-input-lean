import StrongAdditivity.Polar

/-! # A positive contraction interpolating two aligned amplitudes -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {E T : Type} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

omit [DecidableEq E] [DecidableEq T] in
theorem gram_annihilate {C : Matrix E T ℂ} {H : CMatrix T}
    (h : (H - Cᴴ * C).PosSemidef) {N : CMatrix T} (hn : H * N = 0) : C * N = 0 := by
  have hp := h.conjTranspose_mul_mul_same N
  have he : (C * N)ᴴ * (C * N) ≤ 0 := by
    apply sub_nonneg.mp
    rw [Matrix.conjTranspose_mul]
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hn, Matrix.mul_zero] using
      hp.nonneg
  exact conjTranspose_mul_self_eq_zero.mp
    (le_antisymm he (posSemidef_conjTranspose_mul_self _).nonneg)

omit [DecidableEq E] in
theorem gram_effect {R C : Matrix E T ℂ} (hh : (Rᴴ * C).IsHermitian)
    (hp : (Rᴴ * C - Cᴴ * C).PosSemidef) :
    ∃ D : CMatrix E, D.IsHermitian ∧ (D - D * D).PosSemidef ∧ D * R = C := by
  let H := Rᴴ * C
  obtain ⟨P,hP,h₁,h₂⟩ := generalized_inverse hh
  have hN : H * (1 - P * H) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, show H * P * H = H from h₁, sub_self]
  have hc := gram_annihilate hp hN
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hc
  have he : Cᴴ * R = H := by
    simpa only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hh.eq
  refine ⟨C * P * Cᴴ, ?_, ?_, ?_⟩
  · change (C * P * Cᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      hP.eq, Matrix.mul_assoc]
  · have ht := hp.mul_mul_conjTranspose_same (C * P)
    rw [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_sub, Matrix.sub_mul] at ht
    have heq : C * P * (Rᴴ * C) * (P * Cᴴ) = C * P * Cᴴ := by
      simpa only [Matrix.mul_assoc] using congrArg (fun X => C * X * Cᴴ) h₂
    rw [heq] at ht
    simpa only [Matrix.mul_assoc] using ht
  · rw [Matrix.mul_assoc _ Cᴴ R, he]
    exact hc.symm

theorem effect_spectrum {D : CMatrix E} (hh : D.IsHermitian) (hp : (D - D * D).PosSemidef) :
    ∀ i, hh.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  have h : (inFrame hh.eigenvectorUnitary (D - D * D)).PosSemidef :=
    hp.conjTranspose_mul_mul_same _
  rw [inFrame_sub, inFrame_mul, hermitian_frame hh, realDiag_mul] at h
  have he := (h.diag_nonneg (i := i)).1
  simp only [realDiag, Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.zero_re,
    Complex.sub_re, Complex.ofReal_re] at he
  constructor
  · nlinarith [sq_nonneg (hh.eigenvalues i)]
  · nlinarith [sq_nonneg (hh.eigenvalues i - 1)]

end StrongAdditivity
