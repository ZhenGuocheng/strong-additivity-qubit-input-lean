import StrongAdditivity.GridSplit
import StrongAdditivity.Pinching

/-! # The expected Hilbert–Schmidt loss from discarding entries between intervals -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {δ x y : ℝ} {q : ℝ → ℤ → ℝ}

def gridLabel (δ t x : ℝ) := ⌊x/δ-t⌋
def gridEdge (δ t : ℝ) (k : ℤ) := (t+k)*δ

theorem grid_range (hδ : 0 < δ) (t x : ℝ) :
    gridEdge δ t (gridLabel δ t x) ≤ x ∧ x < gridEdge δ t (gridLabel δ t x) + δ := by
  have hh := mul_le_mul_of_nonneg_right (Int.floor_le (x/δ-t)) hδ.le
  have he := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/δ-t)) hδ
  rw [sub_mul,div_mul_cancel₀ _ hδ.ne'] at hh he
  unfold gridEdge gridLabel
  constructor <;> linarith

def grid (U : BasisU A) (d : A → ℝ) (δ : ℝ) (q : ℝ → ℤ → ℝ) (t : ℝ) : Pinching A :=
  ⟨U,fun i => gridLabel δ t (d i),q t⟩

def gridError (U : BasisU A) (d : A → ℝ) (δ : ℝ) (q : ℝ → ℤ → ℝ) (X : CMatrix A) (t : ℝ) :=
  HS (X - (grid U d δ q t).cut X)^2

theorem grid_error_eq (U : BasisU A) (d : A → ℝ) (δ : ℝ) (q : ℝ → ℤ → ℝ) (X : CMatrix A) (t : ℝ) :
    gridError U d δ q X t =
      ∑ i, ∑ j, splitCell (d i/δ) (d j/δ) t * Complex.normSq (inFrame U X i j) := by
  rw [gridError,HS_sq,← hsSq_frame U,hsSq_sum,inFrame_sub,grid,Pinching.cut,in_out_frame]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply,binMask,Matrix.of_apply,gridLabel,splitCell]
  by_cases h : ⌊d i/δ-t⌋ = ⌊d j/δ-t⌋ <;> simp [h]

theorem grid_integrable (U : BasisU A) (d : A → ℝ) (δ : ℝ) (q : ℝ → ℤ → ℝ) (X : CMatrix A) :
    Integrable (gridError U d δ q X) offsetLaw := by
  rw [show gridError U d δ q X = _ from funext (grid_error_eq U d δ q X)]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (split_probability _ _).1.mul_const _

theorem grid_expectation (hδ : 0 < δ) (U : BasisU A) (d : A → ℝ)
    (q : ℝ → ℤ → ℝ) (X : CMatrix A) :
    (∫ t, gridError U d δ q X t ∂offsetLaw) =
      ∑ i, ∑ j, min 1 (δ⁻¹*|d i-d j|) * Complex.normSq (inFrame U X i j) := by
  simp_rw [grid_error_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_mul_const,grid_probability hδ]
    exact fun _ _ => (split_probability _ _).1.mul_const _
  exact fun _ _ => integrable_finsetSum _ fun _ _ => (split_probability _ _).1.mul_const _

end StrongAdditivity
