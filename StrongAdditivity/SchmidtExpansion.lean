import StrongAdditivity.FrameSizes
import StrongAdditivity.SVDGrams
import StrongAdditivity.LocalSupports

/-! # Schmidt expansion on the nonzero coefficients -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A C I : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]

namespace SchmidtExpansion

def conjugate (Y : ReferenceIsometry I C) : ReferenceIsometry I C where
  matrix := Y.matrixᴴᵀ
  isometry := by
    have he : Y.matrixᴴᵀᴴ = Y.matrixᵀ := by ext i j; simp
    rw [he,← Matrix.transpose_mul,Y.isometry,Matrix.transpose_one]

theorem conjugate_adjoint (Y : ReferenceIsometry I C) :
    (conjugate Y).matrixᴴ = Y.matrixᵀ := by
  ext i j
  simp [conjugate]

theorem expansion_iff (z : PureVector (A × C)) (X : ReferenceIsometry I A)
    (Y : ReferenceIsometry I C) (p : Law I) :
    (∀ a c, z.amp (a,c) = ∑ i, (Real.sqrt (p i) : ℂ) * X.matrix a i * Y.matrix c i) ↔
    coeff z.amp = X.matrix * realDiag (fun i => Real.sqrt (p i)) * Y.matrixᵀ := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun a => forall_congr' fun c => ?_
  rw [Matrix.mul_apply]
  simp only [coeff,Matrix.of_apply,realDiag,Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [mul_comm (X.matrix a _)]

end SchmidtExpansion

/-- Two orthonormal families with the same strictly positive Schmidt probabilities. -/
structure SchmidtExpansion (z : PureVector (A × C)) where
  I : Type
  [finite : Fintype I]
  [decideEq : DecidableEq I]
  X : ReferenceIsometry I A
  Y : ReferenceIsometry I C
  p : Law I
  pos : ∀ i, 0 < p i
  expand : ∀ a c, z.amp (a,c) = ∑ i, (Real.sqrt (p i) : ℂ) * X.matrix a i * Y.matrix c i

attribute [instance] SchmidtExpansion.finite SchmidtExpansion.decideEq

theorem schmidt_expansion (z : PureVector (A × C)) : Nonempty (SchmidtExpansion z) := by
  obtain ⟨s⟩ := svd_exists (coeff z.amp)
  have ht : ∑ i, s.vals i = 1 := by
    rw [← s.trace_vals,hsSq,← pure_left,z.state.marginalA.trace_eq_one,Complex.one_re]
  let p : Law s.A := ⟨s.vals,fun i => (s.vals_pos i).le,ht⟩
  refine ⟨⟨s.A,s.L,SchmidtExpansion.conjugate s.R,p,s.vals_pos,?_⟩⟩
  apply (SchmidtExpansion.expansion_iff ..).mpr
  have he : (fun i => Real.sqrt (p i)) = s.d := funext fun i =>
    Real.sqrt_sq (s.pos i).le
  rw [he,SchmidtExpansion.conjugate,Matrix.transpose_transpose]
  exact s.eqn

end StrongAdditivity
