import StrongAdditivity.LabelInverses
import StrongAdditivity.CoefficientFloors

/-! # Cancellation of the middle factors in the four two-label maps -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {I A : Type} [Fintype A] [DecidableEq A]

theorem left_divide {V : CMatrix A} (hv : IsUnit V) (Z : CMatrix A) :
    V⁻¹ * (V * Z) = Z := by
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hv),
    Matrix.one_mul]

theorem right_divide {V R : CMatrix A} (hv : IsUnit (V * R)) (hr : IsUnit R) (Z : CMatrix A) :
    (V * R)⁻¹ * (V * Z * R) = R⁻¹ * Z * R := by
  have h : V * Z * R = (V * R) * (R⁻¹ * Z * R) := by
    rw [← Matrix.mul_assoc (V * R),← Matrix.mul_assoc (V * R),Matrix.mul_assoc V R,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hr),Matrix.mul_one]
  rw [h,left_divide hv]

def rightLabels (W : I → CMatrix A) (i k : I) :=
  labelOp fun b : Bool => W (if b then k else i)

variable (Y W : I → CMatrix A) (i k : I)

omit [DecidableEq A] in
theorem diag_times (z : Parameter) :
    diagonalBlocks (fun j => Y j * W j) i k z =
    diagonalBlocks Y i k z * rightLabels W i k := by
  rw [diagonalBlocks,diagonalBlocks,rightLabels,labelOp_mul]
  simp only [Matrix.smul_mul]

theorem probe_cancellation (hy : ∀ j, IsUnit (Y j)) (c r : ℝ) :
    let z := coordinates (c,r)
    let R := root z ⊗ₖ (1:CMatrix A)
    (rowProbe Y i k z)⁻¹ * rowProbe (fun j => Y j * W j) i k z = rightLabels W i k ∧
    (colProbe Y i k z)⁻¹ * colProbe (fun j => Y j * W j) i k z =
      R⁻¹ * rightLabels W i k * R := by
  dsimp only
  constructor
  · simp only [rowProbe,diag_times]
    rw [← Matrix.mul_assoc (shear _ ⊗ₖ _) _ (rightLabels _ _ _)]
    exact left_divide (row_unit Y hy i k c r) _
  · simp only [colProbe,diag_times]
    exact right_divide (V := diagonalBlocks Y i k _) (col_unit Y hy i k c r)
      (unit_tensor (unit_root _)) _

theorem scaled_times (t : Segment) :
    labelOp (scaledPair (Y i * W i) (Y k * W k) t) =
      labelOp (scaledPair (Y i) (Y k) t) * rightLabels W i k := by
  rw [rightLabels,labelOp_mul]
  congr 1
  funext j
  cases j <;> simp [scaledPair]

variable [Fintype I] [DecidableEq I] (m : Matching I) {l t : Segment}

theorem signed_cancellation (hl : 0 < l.val) (hl' : l.val ≤ 1/2) (ht : l.val ≤ t.val)
    (hy : ∀ j, IsUnit (Y j)) :
    let S := fun X : I → CMatrix A => combine (signCoeffs m i t l) X
    let T := fun X : I → CMatrix A => combine (adjBlocks (signCoeffs m i t l)) X
    let R := (signFactor l ⊗ₖ (1:CMatrix A))ᴴ
    (S Y)⁻¹ * S (fun j => Y j * W j) = rightLabels W i (m.mate i) ∧
    (T Y)⁻¹ * T (fun j => Y j * W j) = R⁻¹ * rightLabels W i (m.mate i) * R := by
  obtain ⟨hs,hu⟩ := sign_units m i Y hl hl' ht hy
  dsimp only
  constructor
  · have form (X : I → CMatrix A) : combine (signCoeffs m i t l) X =
        (signFactor l ⊗ₖ (1:CMatrix A)) * labelOp (scaledPair (X i) (X (m.mate i)) t) :=
      sign_form m i X t l
    rw [form (fun j => Y j * W j),scaled_times,← Matrix.mul_assoc (signFactor _ ⊗ₖ _) _ (rightLabels _ _ _),← form Y]
    exact left_divide hs _
  · have hr := (three_inverses hl hl' (coordinates (0,0)) (signFactor l) (by simp)).1
    rw [sign_column] at hu
    rw [sign_column,sign_column,scaled_times]
    exact right_divide hu (unit_tensor hr).star _

end StrongAdditivity.IntegralProbe
