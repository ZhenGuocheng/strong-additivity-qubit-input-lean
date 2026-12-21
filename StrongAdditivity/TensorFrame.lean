import StrongAdditivity.Polar
import StrongAdditivity.TraceOrder

/-! # Repeating a spectral reference on the coefficient system -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def tensorBasis (U : BasisU A) (V : BasisU B) : BasisU (A × B) :=
  ⟨(U : CMatrix A) ⊗ₖ (V : CMatrix B), Matrix.kronecker_mem_unitary U.2 V.2⟩

theorem frame_tensor (U : BasisU A) (V : BasisU B) (X : CMatrix A) (Y : CMatrix B) :
    inFrame (tensorBasis U V) (X ⊗ₖ Y) = inFrame U X ⊗ₖ inFrame V Y := by
  simp only [inFrame, tensorBasis, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]

omit [Fintype A] [Fintype B] in
theorem diag_tensor (d : A → ℝ) (e : B → ℝ) :
    realDiag d ⊗ₖ realDiag e = realDiag (fun p => d p.1 * e p.2) := by
  rw [realDiag, realDiag, realDiag, Matrix.diagonal_kronecker_diagonal]
  simp only [Complex.ofReal_mul]

theorem cfc_tensor_one_left (A : Type) [Fintype A] [DecidableEq A] {X : CMatrix B}
    (h : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((1 : CMatrix A) ⊗ₖ X) = (1 : CMatrix A) ⊗ₖ cfc f X := by
  let V := h.eigenvectorUnitary
  have hi : inFrame (1 : BasisU A) 1 = realDiag (fun _ => 1) := by simp [realDiag]
  have he := hermitian_frame h
  have hs := frame_tensor (1 : BasisU A) V 1 X
  unfold V at hs
  rw [hi, he, diag_tensor] at hs
  apply inFrame_inj (tensorBasis (1 : BasisU A) V)
  rw [frame_cfc hs, frame_tensor, hi, frame_cfc he, diag_tensor]
  simp only [one_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem tensor_mono_right {X Y : CMatrix A} {P : CMatrix B} (hp : 0 ≤ P) (h : X ≤ Y) :
    X ⊗ₖ P ≤ Y ⊗ₖ P := by
  have hh := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).kronecker
    (nonneg_iff_posSemidef.mp hp)).nonneg
  apply sub_nonneg.mp
  have he : (Y - X) ⊗ₖ P = Y ⊗ₖ P - X ⊗ₖ P := by
    ext i j
    simp [Matrix.kroneckerMap_apply, sub_mul]
  rwa [he] at hh

omit [DecidableEq A] [DecidableEq B] in
theorem tensor_mono_left {X Y : CMatrix B} {P : CMatrix A} (hp : 0 ≤ P) (h : X ≤ Y) :
    P ⊗ₖ X ≤ P ⊗ₖ Y := by
  have hh := ((nonneg_iff_posSemidef.mp hp).kronecker
    (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).nonneg
  apply sub_nonneg.mp
  have he : P ⊗ₖ (Y - X) = P ⊗ₖ Y - P ⊗ₖ X := by
    ext i j
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rwa [he] at hh

end StrongAdditivity
