import StrongAdditivity.TraceOrder
import QIT.States.TraceNorm.PositivePart

/-! # Testing the positive part in a spectral frame -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem inFrame_mono (U : BasisU A) {X Y : CMatrix A} (h : X ≤ Y) :
    inFrame U X ≤ inFrame U Y := conj_mono h _

theorem inFrame_nonneg (U : BasisU A) {X : CMatrix A} (h : 0 ≤ X) :
    0 ≤ inFrame U X := (nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same
      (U : CMatrix A) |>.nonneg

theorem inFrame_mono_iff (U : BasisU A) {X Y : CMatrix A} :
    inFrame U X ≤ inFrame U Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, inFrame_mono U⟩
  have he : outFrame U (inFrame U X) ≤ outFrame U (inFrame U Y) := conj_mono' h _
  rwa [out_in_frame, out_in_frame] at he

def expectation (U : BasisU A) (i : A) (X : CMatrix A) := (inFrame U X i i).re

variable (U : BasisU A) (i : A)

theorem expectation_nonneg {X : CMatrix A} (hx : 0 ≤ X) : 0 ≤ expectation U i X :=
  ((nonneg_iff_posSemidef.mp (inFrame_nonneg U hx)).diag_nonneg (i := i)).1

@[simp] theorem expectation_one : expectation U i 1 = 1 := by simp [expectation]

@[simp] theorem expectation_add (X Y : CMatrix A) :
    expectation U i (X + Y) = expectation U i X + expectation U i Y := by simp [expectation]

@[simp] theorem expectation_sub (X Y : CMatrix A) :
    expectation U i (X - Y) = expectation U i X - expectation U i Y := by simp [expectation]

@[simp] theorem expectation_smul (r : ℝ) (X : CMatrix A) :
    expectation U i (r • X) = r * expectation U i X := by
  rw [expectation, expectation, inFrame_smul, Matrix.smul_apply, Complex.smul_re]
  rfl

theorem expectation_mono {X Y : CMatrix A} (h : X ≤ Y) :
    expectation U i X ≤ expectation U i Y := by
  simpa only [expectation_sub, sub_nonneg] using expectation_nonneg U i (sub_nonneg.mpr h)

theorem expectation_sum (X : CMatrix A) : ∑ i, expectation U i X = X.trace.re := by
  rw [← inFrame_trace U, Matrix.trace, Complex.re_sum]
  rfl

theorem expectation_diag {X : CMatrix A} {d : A → ℝ} (he : inFrame U X = realDiag d) :
    expectation U i X = d i := by simp [expectation, he, realDiag]

theorem self_le_positive {X : CMatrix A} (hx : X.IsHermitian) :
    X ≤ X⁺ := by
  calc
    _ = X⁺ - X⁻ := (CFC.posPart_sub_negPart X hx.isSelfAdjoint).symm
    _ ≤ X⁺ := sub_le_self _ (CFC.negPart_nonneg X)

theorem positive_expectation {X : CMatrix A} (hx : X.IsHermitian) :
    max (expectation U i X) 0 ≤ expectation U i X⁺ :=
  max_le (expectation_mono U i (self_le_positive hx)) (expectation_nonneg U i (CFC.posPart_nonneg X))

end StrongAdditivity
