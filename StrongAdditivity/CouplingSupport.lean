import StrongAdditivity.Polar
import StrongAdditivity.Wires

/-! # Support of a coupling on the product of the marginal supports -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem annihilate {P X : CMatrix A} (hp : P.PosSemidef)
    (ht : (P*(X*Xᴴ)).trace = 0) : P*X = 0 := by
  let R := CFC.sqrt P
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have he : Rᴴ*R = P := by
    rw [hr.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
  have hz : R*X = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Rᴴ,he,trace_mul_comm,Matrix.mul_assoc]
    exact ht
  rw [← he,Matrix.mul_assoc,hz,Matrix.mul_zero]

theorem restrict_left (ω : State (A × B)) {P : CMatrix A}
    (hp : ω.marginalA.matrix * P = ω.marginalA.matrix) :
    ω.matrix * (P ⊗ₖ (1:CMatrix B)) = ω.matrix := by
  have hh : partialTraceB ω.matrix * (1-P) = 0 := by
    rw [← State.marginalA_matrix,Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h := annihilate (X := (1-P) ⊗ₖ (1:CMatrix B)) ω.pos (by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.mul_one]
    change (ω.matrix * (Matrix.kronecker ((1-P)*(1-P)ᴴ) (1:CMatrix B))).trace = 0
    rw [trace_mul_kronecker_one_right_eq_partialTraceB,
      ← Matrix.mul_assoc,hh,Matrix.zero_mul,trace_zero])
  have hsub : (1-P) ⊗ₖ (1:CMatrix B) = 1 - P ⊗ₖ (1:CMatrix B) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_kronecker,sub_add_cancel,one_kronecker_one]
  rw [hsub,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  exact h.symm

theorem restrict_right (ω : State (A × B)) {P : CMatrix B}
    (hp : ω.marginalB.matrix * P = ω.marginalB.matrix) :
    ω.matrix * ((1:CMatrix A) ⊗ₖ P) = ω.matrix := by
  have hh : partialTraceA ω.matrix * (1-P) = 0 := by
    rw [← State.marginalB_matrix,Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h := annihilate (X := (1:CMatrix A) ⊗ₖ (1-P)) ω.pos (by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.mul_one]
    change (ω.matrix * (Matrix.kronecker (1:CMatrix A) ((1-P)*(1-P)ᴴ))).trace = 0
    rw [← partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right,
      ← Matrix.mul_assoc,hh,Matrix.zero_mul,trace_zero])
  have hsub : (1:CMatrix A) ⊗ₖ (1-P) = 1 - (1:CMatrix A) ⊗ₖ P := by
    apply eq_sub_iff_add_eq.mpr
    rw [← kronecker_add,sub_add_cancel,one_kronecker_one]
  rw [hsub,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  exact h.symm

omit [DecidableEq A] in
theorem trace_right (X : CMatrix (A × B)) (U : CMatrix A) :
    partialTraceB (X * (U ⊗ₖ (1:CMatrix B))) = partialTraceB X * U := by
  ext i j
  simp [partialTraceB, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Finset.sum_mul]
  rw [Finset.sum_comm]

end MarginalCost

end StrongAdditivity
