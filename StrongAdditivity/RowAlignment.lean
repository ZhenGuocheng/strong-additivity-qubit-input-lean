import StrongAdditivity.GramEffect
import StrongAdditivity.UnitarySpectrum

/-! # Simultaneous row alignment for two rectangular amplitudes -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {E T : Type} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]

theorem aligned_pair (A C : Matrix E T ℂ) (hp : (Aᴴ * C).PosSemidef) :
    ∃ (U : BasisU E) (d : E → ℝ) (L : Matrix E T ℂ),
      (∀ j, d j ∈ Set.Icc (0 : ℝ) 1) ∧
      (U : CMatrix E) * A = realDiag (fun j => 1 - d j) * L ∧
      (U : CMatrix E) * C = realDiag d * L := by
  have hh : ((A + C)ᴴ * C).PosSemidef := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul]
    exact hp.add (posSemidef_conjTranspose_mul_self _)
  have he : ((A + C)ᴴ * C - Cᴴ * C).PosSemidef := by
    rwa [Matrix.conjTranspose_add, Matrix.add_mul, add_sub_cancel_right]
  obtain ⟨D,hD,hc,hd⟩ := gram_effect hh.isHermitian he
  let V := hD.eigenvectorUnitary
  let d := hD.eigenvalues
  let U := star V
  let L := (U : CMatrix E) * (A + C)
  have h₀ : (U : CMatrix E) * D * (V : CMatrix E) = realDiag d := hermitian_frame hD
  have h₁ : (V : CMatrix E) * (U : CMatrix E) = 1 := V.2.2
  have h₂ : (U : CMatrix E) * C = realDiag d * L := by
    rw [← h₀, show L = (U : CMatrix E) * (A + C) from rfl, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (V : CMatrix E), h₁, Matrix.mul_one, Matrix.mul_assoc, hd]
  refine ⟨U, d, L, effect_spectrum hD hc, ?_, h₂⟩
  have hem : realDiag (fun j => 1 - d j) = 1 - realDiag d := by
    ext i j
    by_cases ht : i = j <;> simp [ht, realDiag]
  rw [hem, Matrix.sub_mul, Matrix.one_mul, ← h₂]
  unfold L
  rw [Matrix.mul_add, add_sub_cancel_right]

theorem two_row_alignment (X : Fin 2 → Matrix E T ℂ) :
    ∃ (U : BasisU E) (V : BasisU T) (u : T → Fin 2 → ℂ) (d : Fin 2 → E → ℝ)
        (L : Matrix E T ℂ),
      (∀ k i, star (u k i) * u k i = 1) ∧ (∀ i j, 0 ≤ d i j) ∧
      ∀ i j k, u k i * ((U : CMatrix E) * X i * (V : CMatrix T)) j k =
        (d i j : ℂ) * L j k := by
  obtain ⟨W,hW⟩ := polar_right ((X 0)ᴴ * X 1)
  rw [Matrix.mul_assoc] at hW
  obtain ⟨U,d,L,hd,ha,hb⟩ := aligned_pair (X 0) (X 1 * (W : CMatrix T)) hW
  obtain ⟨V,z,hz,hw⟩ := unitary_spectral W
  refine ⟨U, V, fun k => ![1,z k], ![fun j => 1 - d j, d], L * (V : CMatrix T), ?_, ?_, ?_⟩
  · intro k i
    fin_cases i
    · simp
    · change star (z k) * z k = 1
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
  · intro i j
    fin_cases i
    · exact sub_nonneg.mpr (hd j).2
    · exact (hd j).1
  · intro i j k
    fin_cases i
    · change 1 * ((U : CMatrix E) * X 0 * (V : CMatrix T)) j k = _
      rw [ha, Matrix.mul_assoc, one_mul, realDiag, Matrix.diagonal_mul]
      rfl
    · change z k * ((U : CMatrix E) * X 1 * (V : CMatrix T)) j k = _
      rw [mul_comm, ← Matrix.mul_diagonal, Matrix.mul_assoc, ← hw,
        ← Matrix.mul_assoc _ (W : CMatrix T), Matrix.mul_assoc (U : CMatrix E) (X 1), hb,
        Matrix.mul_assoc, realDiag, Matrix.diagonal_mul]
      rfl

end StrongAdditivity
