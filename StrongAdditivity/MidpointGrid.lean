import StrongAdditivity.GridCut
import StrongAdditivity.PinchOrder

/-! # Midpoint rounding preserving every matrix commuting with the observable -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {δ x y : ℝ} {q : ℝ → ℤ → ℝ}

def midValue (δ t : ℝ) (k : ℤ) := gridEdge δ t k + δ/2

theorem midpoint_error (hδ : 0 < δ) (x t : ℝ) :
    |x - midValue δ t (gridLabel δ t x)| ≤ δ/2 := by
  obtain ⟨hl,hr⟩ := grid_range hδ t x
  rw [midValue,abs_le]
  constructor <;> linarith

theorem midpoint_norm (hδ : 0 < δ) (he : inFrame U X = realDiag d) (t : ℝ) :
    ‖X-(grid U d δ (midValue δ) t).round‖ ≤ δ/2 := by
  rw [← norm_inFrame U,inFrame_sub,he,grid,Pinching.round,in_out_frame]
  have hr : ∀ g : A → ℝ, realDiag d - realDiag g = realDiag (fun i => d i - g i) := by
    intro g
    ext i j
    by_cases h : i = j <;> simp [realDiag,h]
  rw [hr]
  exact realDiag_norm (by positivity) fun i => midpoint_error hδ (d i) t

theorem grid_fixed (he : inFrame U X = realDiag d) (hc : X * Y = Y * X) :
    (grid U d δ q t).cut Y = Y := by
  apply inFrame_inj U
  rw [grid,Pinching.cut,in_out_frame]
  exact binMask_fixed (d := d) (gridLabel δ t) (by
    rw [← he,← inFrame_mul,← inFrame_mul,hc])

theorem midpoint_fixed (he : inFrame U X = realDiag d) (δ t : ℝ) :
    (grid U d δ (midValue δ) t).cut (grid U d δ (midValue δ) t).round =
      (grid U d δ (midValue δ) t).round ∧
    (grid U d δ (midValue δ) t).cut X = X :=
  ⟨Pinching.cut_round _,grid_fixed he rfl⟩

end StrongAdditivity
