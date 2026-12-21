import StrongAdditivity.SpectralCut

/-! # Assembling upper bounds for compressions of a positive matrix -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A J : Type} [Fintype A] [DecidableEq A]

theorem gram_interchange (X : CMatrix A) {c : ℝ} (hc : 0 ≤ c) :
    X * Xᴴ ≤ c • (1 : CMatrix A) ↔ Xᴴ * X ≤ c • (1 : CMatrix A) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← CStarAlgebra.norm_le_iff_le_algebraMap _
    hc (posSemidef_self_mul_conjTranspose X).nonneg,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ hc (posSemidef_conjTranspose_mul_self X).nonneg,
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_self_mul_star, CStarRing.norm_star_mul_self]

theorem sum_compressions {H : CMatrix A} (hh : 0 ≤ H) {s : Finset J}
    {P : J → CMatrix A} {b : J → ℝ}
    (hp : ∀ j ∈ s, (P j)ᴴ = P j ∧ P j * P j = P j)
    (hc : 1 ≤ ∑ j ∈ s, P j)
    (hb : ∀ j ∈ s, 0 ≤ b j) (h : ∀ j ∈ s, P j * H * P j ≤ b j • (1 : CMatrix A)) :
    H ≤ (∑ j ∈ s, b j) • (1 : CMatrix A) := by
  let R := CFC.sqrt H
  have hr : R.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have he : R * R = H := CFC.sqrt_mul_sqrt_self _ hh
  have h₁ (j : J) (hj : j ∈ s) : R * P j * R ≤ b j • (1 : CMatrix A) := by
    obtain ⟨ha,he'⟩ := hp j hj
    have hx := (gram_interchange (P j * R) (hb j hj)).mp (by
      rw [Matrix.conjTranspose_mul, hr.eq, ha, ← Matrix.mul_assoc, Matrix.mul_assoc (P j) R R, he]
      exact h j hj)
    rwa [Matrix.conjTranspose_mul, hr.eq, ha, ← Matrix.mul_assoc, Matrix.mul_assoc _ (P j) (P j),
      he'] at hx
  have h₂ := conj_mono hc R
  rw [hr.eq, Matrix.mul_one, he, Matrix.mul_sum, Matrix.sum_mul] at h₂
  rw [Finset.sum_smul]
  exact h₂.trans (Finset.sum_le_sum h₁)

theorem cut_cover (U : BasisU A) {s : Finset J} (p : J → Finset A)
    (h : ∀ i, ∃ j ∈ s, i ∈ p j) : 1 ≤ ∑ j ∈ s, cut U (p j) := by
  have he : inFrame U (∑ j ∈ s, cut U (p j)) =
      realDiag (fun i => ∑ j ∈ s, if i ∈ p j then (1 : ℝ) else 0) := by
    have hs : inFrame U (∑ j ∈ s, cut U (p j)) = ∑ j ∈ s, inFrame U (cut U (p j)) := by
      simp only [inFrame, Matrix.mul_sum, Matrix.sum_mul]
    rw [hs]
    simp_rw [frame_cut]
    ext i k
    by_cases hik : i = k
    · subst k
      simp only [Matrix.sum_apply, realDiag, Matrix.diagonal_apply_eq, Complex.ofReal_sum]
    · simp [Matrix.sum_apply, realDiag, hik]
  rw [← inFrame_mono_iff U, he, inFrame_one, ← realDiag_one A]
  apply realDiag_mono
  intro i
  obtain ⟨j,hj,hi⟩ := h i
  simpa only [hi, ↓reduceIte] using Finset.single_le_sum
    (f := fun j => if i ∈ p j then (1 : ℝ) else 0)
    (fun j _ => by split <;> simp) hj

end StrongAdditivity
