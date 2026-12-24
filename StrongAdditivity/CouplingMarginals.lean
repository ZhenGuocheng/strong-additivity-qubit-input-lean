import StrongAdditivity.CouplingDirection
import StrongAdditivity.CouplingMap

/-! # Partial traces of the perturbed coupling and its value at the product -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem smul_B (a : ℝ) (X : CMatrix (A × B)) :
    partialTraceB (a • X) = a • partialTraceB X := partialTraceB_smul (a:ℂ) X

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem smul_A (a : ℝ) (X : CMatrix (A × B)) :
    partialTraceA (a • X) = a • partialTraceA X := partialTraceA_smul (a:ℂ) X

variable {ρ : State A} {ω : State (A × A)} {K : CMatrix (A × A)} {c t : ℝ}

theorem Direction.output_left (hd : Direction ρ ω K) (hp : 0 ≤ c*t^2) (hq : c*t^2 ≤ 1)
    (X : CMatrix A) :
    partialTraceB (perturb (ρ.prod ρ) K c t (X ⊗ₖ ρ.matrix)) = (noise ρ hp hq).map X := by
  have hz : partialTraceB ((X ⊗ₖ ρ.matrix) * Kᴴ) = 0 := by
    have h := congrArg Matrix.conjTranspose (hd.left Xᴴ)
    rw [partialTraceB_conjTranspose,conjTranspose_mul,conjTranspose_kronecker,
      conjTranspose_conjTranspose,ρ.pos.isHermitian.eq,conjTranspose_zero] at h
    exact h
  have hb : partialTraceB (X ⊗ₖ ρ.matrix) = X := by
    change partialTraceB (X.kronecker ρ.matrix) = X
    rw [partialTraceB_kronecker,ρ.trace_eq_one]
    exact one_smul ℂ X
  rw [perturb_apply,noise_apply,partialTraceB_sub,partialTraceB_add,smul_B,smul_B,smul_B,
    hb,partialTraceB_smul,← State.marginalA_matrix,prod_left,trace_kronecker,
    ρ.trace_eq_one,mul_one,partialTraceB_add,hd.left,hz,add_zero,smul_zero,sub_zero]

theorem Direction.output_right (hd : Direction ρ ω K) (hp : 0 ≤ c*t^2) (hq : c*t^2 ≤ 1)
    (X : CMatrix A) :
    partialTraceA (perturb (ρ.prod ρ) K c t (ρ.matrix ⊗ₖ X)) = (noise ρ hp hq).map X := by
  have hz : partialTraceA ((ρ.matrix ⊗ₖ X) * Kᴴ) = 0 := by
    have h := congrArg Matrix.conjTranspose (hd.right Xᴴ)
    rw [partialTraceA_conjTranspose,conjTranspose_mul,conjTranspose_kronecker,
      conjTranspose_conjTranspose,ρ.pos.isHermitian.eq,conjTranspose_zero] at h
    exact h
  have hb : partialTraceA (ρ.matrix ⊗ₖ X) = X := by
    change partialTraceA (ρ.matrix.kronecker X) = X
    rw [partialTraceA_kronecker,ρ.trace_eq_one]
    exact one_smul ℂ X
  rw [perturb_apply,noise_apply,partialTraceA_sub,partialTraceA_add,smul_A,smul_A,smul_A,
    hb,partialTraceA_smul,← State.marginalB_matrix,prod_right,trace_kronecker,
    ρ.trace_eq_one,one_mul,partialTraceA_add,hd.right,hz,add_zero,smul_zero,sub_zero]

theorem Direction.product (hd : Direction ρ ω K) (c t : ℝ) :
    perturb (ρ.prod ρ) K c t (ρ.prod ρ).matrix =
    (ρ.prod ρ).matrix + t • ((ρ.prod ρ).matrix - ω.matrix) := by
  have hh := congrArg Matrix.conjTranspose hd.change
  rw [conjTranspose_mul,conjTranspose_sub,(ρ.prod ρ).pos.isHermitian.eq,
      ω.pos.isHermitian.eq] at hh
  rw [perturb_apply, (ρ.prod ρ).trace_eq_one,one_smul,hd.change,hh]
  module

end MarginalCost

end StrongAdditivity
