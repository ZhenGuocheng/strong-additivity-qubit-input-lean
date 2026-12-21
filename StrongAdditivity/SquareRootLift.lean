import StrongAdditivity.GramSandwich
import StrongAdditivity.Polar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # Lifting increases of Gram matrices through a fixed polar factor -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Z : CMatrix A}

theorem hsSq_sqrt_add (hx : 0 ≤ X) (hz : 0 ≤ Z) :
    hsSq (CFC.sqrt (X+Z) - CFC.sqrt X) ≤ Z.trace.re := by
  let S := CFC.sqrt X
  let T := CFC.sqrt (X+Z)
  have hs : 0 ≤ S := CFC.sqrt_nonneg _
  have ht : 0 ≤ T := CFC.sqrt_nonneg _
  have hS : S * S = X := CFC.sqrt_mul_sqrt_self _ hx
  have hT : T * T = X + Z := CFC.sqrt_mul_sqrt_self _ (add_nonneg hx hz)
  have he : (T-S)ᴴ = T-S :=
    ((nonneg_iff_posSemidef.mp ht).isHermitian.sub (nonneg_iff_posSemidef.mp hs).isHermitian).eq
  have hh := trPair_mono hs (show S ≤ T from CFC.sqrt_le_sqrt _ _ (le_add_of_nonneg_right hz))
  rw [trPair,trPair,hS] at hh
  change hsSq (T-S) ≤ Z.trace.re
  rw [hsSq,he, Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hT,hS,
    Matrix.trace_sub, Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_comm T S]
  simp only [Complex.add_re,Complex.sub_re]
  linarith

def polarLift (X : CMatrix A) (U : BasisU A) := CFC.sqrt X * (U : CMatrix A)

theorem polarLift_left (hx : 0 ≤ X) (U : BasisU A) : polarLift X U * (polarLift X U)ᴴ = X := by
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  rw [polarLift, Matrix.conjTranspose_mul, hh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ (U : CMatrix A),
    show (U : CMatrix A) * (U : CMatrix A)ᴴ = 1 from U.2.2,Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ hx]

theorem polarLift_right (hx : 0 ≤ X) (U : BasisU A) :
    (polarLift X U)ᴴ * polarLift X U = inFrame U X := by
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  rw [polarLift, Matrix.conjTranspose_mul, hh.eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt X) (CFC.sqrt X),
    CFC.sqrt_mul_sqrt_self _ hx]
  rfl

theorem polarLift_cost (hx : 0 ≤ X) (hz : 0 ≤ Z) (U : BasisU A) :
    hsSq (polarLift (X+Z) U - polarLift X U) ≤ Z.trace.re := by
  rw [polarLift,polarLift,← Matrix.sub_mul,hsSq,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U : CMatrix A),show (U : CMatrix A) * (U : CMatrix A)ᴴ = 1 from U.2.2,
    Matrix.mul_one]
  exact hsSq_sqrt_add hx hz

end StrongAdditivity
