import StrongAdditivity.SchmidtMate
import StrongAdditivity.FrameOrder
import StrongAdditivity.RowMeasurement

/-! # Partial inner products, projectors and eigenvalues of a reduced state -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] in
theorem mass_dot (v : A → ℂ) : mass v = (star v ⬝ᵥ v).re := by
  rw [mass,rankOneMatrix_trace,dotProduct_comm]
  rfl

omit [DecidableEq A] [DecidableEq B] in
theorem mass_adjoint (M : Matrix A B ℂ) (v : A → ℂ) :
    mass (Mᴴ *ᵥ v) = (star v ⬝ᵥ ((M * Mᴴ) *ᵥ v)).re := by
  rw [mass_dot,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem mass_lift (T : ReferenceIsometry A B) (z : A → ℂ) :
    mass (T.matrix *ᵥ z) = mass z := by
  rw [mass_dot,frame_inner,mass_dot]

theorem projection_mass (T : ReferenceIsometry A B) (x : B → ℂ) :
    mass (T.imageProjector *ᵥ x) = mass (T.matrixᴴ *ᵥ x) := by
  rw [ReferenceIsometry.imageProjector,← Matrix.mulVec_mulVec,mass_lift]

theorem projection_shrinks (T : ReferenceIsometry A B) (x : B → ℂ) :
    mass (T.imageProjector *ᵥ x) ≤ mass x := by
  have h := (Complex.nonneg_iff.mp (T.one_sub_imageProjector_posSemidef.dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg] at h
  rw [projection_mass,mass_adjoint,mass_dot]
  exact h

theorem contraction_eigenvalue (x : PureVector (A × B)) (i : A) :
    ∃ b : PureVector A, mass ((coeff x.amp)ᴴ *ᵥ b.amp) =
      x.state.marginalA.pos.isHermitian.eigenvalues i := by
  let hh := x.state.marginalA.pos.isHermitian
  let U := hh.eigenvectorUnitary
  refine ⟨columnKet (asIso U) i,?_⟩
  rw [mass_adjoint,← pure_left,← expectation_diag U i (hermitian_frame hh)]
  have he : (columnKet (asIso U) i).amp = fun j => (U : CMatrix A) j i :=
    funext fun j => column_amp _ _ _
  rw [he,expectation,inFrame,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
  rfl

end StrongAdditivity
