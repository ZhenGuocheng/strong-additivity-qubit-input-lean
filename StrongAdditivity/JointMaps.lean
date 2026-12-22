import StrongAdditivity.ProbeMaps

/-! # Joint continuity on the closed rectangle of coefficient parameters -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I : Type} [DecidableEq I] {i k : I} {X Z : CMatrix Bool} {x y : ℝ}

@[fun_prop] theorem continuous_amp (b : Bool) :
    Continuous (fun z => amp z b) := by
  cases b
  · exact continuous_first
  · exact continuous_second

@[fun_prop] theorem continuous_spot (b : Bool) (x : Parameter → ℝ) (hx : Continuous x) :
    Continuous (fun z => spot b (x z)) := by
  refine continuous_matrix fun i j => ?_
  simp only [spot,of_apply]
  split_ifs <;> fun_prop

@[fun_prop] theorem continuous_row (b : Bool) :
    Continuous (fun z => row z b) :=
  continuous_shear.matrix_mul (continuous_spot b _ (continuous_amp b))

@[fun_prop] theorem continuous_column (b : Bool) :
    Continuous (fun z => column z b) :=
  (continuous_spot b _ (continuous_amp b)).matrix_mul continuous_root

@[fun_prop] theorem continuous_rowWeight (b : Bool) :
    Continuous (fun z => rowWeight z b) := by
  cases b <;> simp only [rowWeight,Bool.false_eq_true,↓reduceIte] <;> fun_prop

@[fun_prop] theorem continuous_colWeight (b : Bool) :
    Continuous (fun z => colWeight z b) := by unfold colWeight; fun_prop

theorem continuous_slots (i k : I) {L R : Parameter → CMatrix Bool}
    (hl : Continuous L) (hr : Continuous R) : Continuous (fun z => slots i k (L z) (R z)) := by
  refine continuous_pi fun j => ?_
  unfold slots
  split_ifs <;> fun_prop

theorem continuous_charges (i k : I) {l r : Parameter → ℝ}
    (hl : Continuous l) (hr : Continuous r) : Continuous (fun z => charges i k (l z) (r z)) := by
  refine continuous_pi fun j => ?_
  unfold charges
  split_ifs <;> fun_prop

variable [Fintype I]

theorem joint_row (h : i ≠ k) : Joint (rowMap h) := by
  exact joint_coefficients (fun z => slots i k (row z false) (row z true))
    (fun z => charges i k (rowWeight z false) (rowWeight z true))
    (fun z => (rowMap h z).orthogonal) (fun z => (rowMap h z).bounded)
    (continuous_slots _ _ (continuous_row _) (continuous_row _))
    (continuous_charges _ _ (continuous_rowWeight _) (continuous_rowWeight _))

theorem joint_col (h : i ≠ k) : Joint (colMap h) := by
  exact joint_coefficients (fun z => slots i k (column z false) (column z true))
    (fun z => charges i k (colWeight z false) (colWeight z true))
    (fun z => (colMap h z).orthogonal) (fun z => (colMap h z).bounded)
    (continuous_slots _ _ (continuous_column _) (continuous_column _))
    (continuous_charges _ _ (continuous_colWeight _) (continuous_colWeight _))

end StrongAdditivity.IntegralProbe
