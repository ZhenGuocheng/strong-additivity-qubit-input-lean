import StrongAdditivity.ProbeLabels

/-! # Coefficient norms and supports of both two-label maps -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

def spot (b : Bool) (x : ℝ) : CMatrix Bool :=
  of fun i j => if i = b ∧ j = b then ((x/2 : ℝ) : ℂ) else 0

def amp (z : Parameter) (b : Bool) : ℝ := if b then second z else first z

def column (z : Parameter) (b : Bool) := spot b (amp z b) * root z
def row (z : Parameter) (b : Bool) := shear z * spot b (amp z b)

def rowWeight (z : Parameter) (b : Bool) :=
  (if b then 1 + mix z ^ 2 else 1) * (amp z b / 2)^2

def colWeight (z : Parameter) (b : Bool) := (amp z b / 2)^2

theorem spot_zero (x y : ℝ) : spot false x * (spot true y)ᴴ = 0 := by
  ext i j
  cases i <;> cases j <;> simp [spot,Matrix.mul_apply]

theorem column_gram (z : Parameter) (b : Bool) :
    column z b * (column z b)ᴴ = spot b (amp z b) * (spot b (amp z b))ᴴ := by
  rw [column,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (root z),root_gram]
  ext i j
  cases b <;> cases i <;> cases j <;> simp [spot,correlation,Matrix.mul_apply]

theorem row_zero (z : Parameter) : row z false * (row z true)ᴴ = 0 := by
  rw [row,row,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (spot _ _),
    spot_zero,Matrix.zero_mul,Matrix.mul_zero]

theorem column_inner (z : Parameter) (b : Bool) :
    hsInner (column z b) (column z b) = (colWeight z b : ℂ) := by
  rw [hsInner,Matrix.trace_mul_comm,column_gram]
  cases b <;> simp [spot,Matrix.trace,Matrix.mul_apply,colWeight,sq,map_ofNat]

theorem row_inner (z : Parameter) (b : Bool) :
    hsInner (row z b) (row z b) = (rowWeight z b : ℂ) := by
  cases b <;> simp [hsInner_apply,row,shear,spot,Matrix.mul_apply,rowWeight,map_ofNat] <;> ring

theorem column_cross (z : Parameter) : hsInner (column z false) (column z true) = 0 := by
  simp [hsInner_apply,column,spot,Matrix.mul_apply]

theorem row_cross (z : Parameter) : hsInner (row z false) (row z true) = 0 := by
  simp [hsInner_apply,row,spot,Matrix.mul_apply]

theorem column_off (z : Parameter) (b e : Bool) : column z b (!b) e = 0 := by
  cases b <;> simp [column,spot,Matrix.mul_apply]

theorem row_off (z : Parameter) (b e : Bool) : (row z b)ᴴ (!b) e = 0 := by
  cases b <;> simp [row,spot,Matrix.mul_apply]

theorem col_bound (z : Parameter) (b : Bool) : colWeight z b ≤ 1/4 := by
  unfold colWeight amp
  rw [div_pow]
  split <;> rw [show (2:ℝ)^2 = 4 by norm_num] <;>
    first | rw [second_sq]; linarith [z.1.property.1] | rw [first_sq]; linarith [z.1.property.2]

theorem row_bound (z : Parameter) (b : Bool) : rowWeight z b ≤ 1 := by
  apply le_trans (b := 2 * colWeight z b)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := mix_range z
    split <;> nlinarith
  linarith [col_bound z b]

end StrongAdditivity.IntegralProbe
