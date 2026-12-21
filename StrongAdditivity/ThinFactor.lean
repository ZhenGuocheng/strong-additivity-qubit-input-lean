import StrongAdditivity.Frame

/-! # Singular factorization for a rectangular matrix of full column rank -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] in
@[simp] theorem realDiag_adjoint (d : A → ℝ) : (realDiag d)ᴴ = realDiag d := by
  simp [realDiag, Matrix.diagonal_conjTranspose]

theorem realDiag_mul (d e : A → ℝ) :
    realDiag d * realDiag e = realDiag (fun i => d i * e i) := by
  simp [realDiag, Matrix.diagonal_mul_diagonal]

theorem realDiag_inv (d : A → ℝ) (hd : ∀ i, 0 < d i) :
    realDiag (fun i => (d i)⁻¹) * realDiag d = 1 := by
  rw [realDiag_mul]
  simp [realDiag, fun i => inv_mul_cancel₀ (hd i).ne']

theorem full_spectral {X : CMatrix A} (hp : X.PosSemidef)
    (hr : X.rank = Fintype.card A) : ∀ i, 0 < hp.isHermitian.eigenvalues i := by
  intro i
  rw [hp.isHermitian.rank_eq_card_non_zero_eigs] at hr
  apply lt_of_le_of_ne (hp.eigenvalues_nonneg i)
  intro he
  exact (Fintype.card_subtype_lt (p := fun j => hp.isHermitian.eigenvalues j ≠ 0)
    (x := i) (not_not.mpr he.symm)).ne hr

theorem thin_factor (M : Matrix B A ℂ) (hr : M.rank = Fintype.card A) :
    ∃ (V : ReferenceIsometry A B) (W : BasisU A) (d : A → ℝ),
      (∀ i, 0 < d i) ∧ M = V.matrix * realDiag d * star (W : CMatrix A) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self M
  let W := hp.isHermitian.eigenvectorUnitary
  let ev := hp.isHermitian.eigenvalues
  let d := fun i => √(ev i)
  let r := fun i => (d i)⁻¹
  have hev : ∀ i, 0 < ev i := full_spectral hp ((rank_conjTranspose_mul_self M).trans hr)
  have hd (i : A) : 0 < d i := Real.sqrt_pos.mpr (hev i)
  let P := M * (W : CMatrix A) * realDiag r
  have he : Pᴴ * P = 1 := by
    have h := hermitian_frame hp.isHermitian
    have hh : star (W : CMatrix A) * (Mᴴ * M) * (W : CMatrix A) = realDiag ev := h
    have h₁ : (M * (W : CMatrix A))ᴴ * (M * (W : CMatrix A)) = realDiag ev := by
      rw [conjTranspose_mul, ← Matrix.star_eq_conjTranspose]
      simpa only [Matrix.mul_assoc] using hh
    unfold P
    rw [Matrix.conjTranspose_mul, realDiag_adjoint,
      ← Matrix.mul_assoc, Matrix.mul_assoc (realDiag r), h₁, realDiag_mul, realDiag_mul]
    have hf : (fun i => r i * ev i * r i) = fun _ : A => (1 : ℝ) := by
      funext i
      have hs : d i ^ 2 = ev i := Real.sq_sqrt (hev i).le
      change (d i)⁻¹ * ev i * (d i)⁻¹ = 1
      rw [← hs]
      have := hd i
      field_simp
    rw [hf]
    simp [realDiag]
  refine ⟨⟨P,he⟩, W, d, hd, ?_⟩
  change M = M * (W : CMatrix A) * realDiag r * realDiag d * star (W : CMatrix A)
  rw [Matrix.mul_assoc (M * _), realDiag_inv d hd, Matrix.mul_one, Matrix.mul_assoc,
    W.2.2, Matrix.mul_one]

end StrongAdditivity
