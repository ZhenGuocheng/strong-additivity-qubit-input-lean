import StrongAdditivity.PencilGap
import StrongAdditivity.GramSandwich

/-! # Parallel sum of positive matrices and the resolvent difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def parallelSum (X Y : CMatrix A) := X - X * (X+Y)⁻¹ * X

variable {X Y T : CMatrix A}

theorem parallelSum_comm (h : (X+Y).PosDef) : parallelSum X Y = parallelSum Y X := by
  have hl : X * (X+Y)⁻¹ + Y * (X+Y)⁻¹ = 1 := by rw [← Matrix.add_mul, pd_mul_inv h]
  have hr : (X+Y)⁻¹ * X + (X+Y)⁻¹ * Y = 1 := by rw [← Matrix.mul_add, pd_inv_mul h]
  have he₁ := congrArg (fun Z => Z * X) hl
  have he₂ := congrArg (fun Z => Y * Z) hr
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc] at he₁ he₂
  rw [parallelSum, parallelSum, add_comm Y X]
  calc
    _ = Y * (X + Y)⁻¹ * X := sub_eq_of_eq_add (by rw [add_comm]; exact he₁.symm)
    _ = _ := eq_sub_of_add_eq he₂

theorem parallelSum_nonneg (hx : X.PosDef) (hy : 0 ≤ Y) : 0 ≤ parallelSum X Y :=
  sub_nonneg.mpr (compression_inverse_le (hx.add_posSemidef (nonneg_iff_posSemidef.mp hy))
    hx.posSemidef.nonneg (le_add_of_nonneg_right hy))

theorem parallelSum_mono (ht : 0 ≤ T) (hx : X.PosDef) (hy : Y.PosDef) (h : X ≤ Y) :
    parallelSum X T ≤ parallelSum Y T := by
  have ht' := nonneg_iff_posSemidef.mp ht
  rw [parallelSum_comm (hx.add_posSemidef ht'), parallelSum_comm (hy.add_posSemidef ht'),
    parallelSum, parallelSum]
  apply sub_le_sub_left
  have he := pd_inv_antitone (PosDef.posSemidef_add ht' hx) (PosDef.posSemidef_add ht' hy)
    (add_le_add le_rfl h)
  simpa only [ht'.isHermitian.eq] using conj_mono he T

theorem pd_inv_smul (hx : X.PosDef) {r : ℝ} (hr : 0 < r) : (r • X)⁻¹ = r⁻¹ • X⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hr.ne', pd_inv_mul hx]

theorem parallelSum_scale (h : (X+Y).PosDef) {r : ℝ} (hr : 0 < r) :
    parallelSum (r • X) (r • Y) = r • parallelSum X Y := by
  rw [parallelSum, ← smul_add, pd_inv_smul h hr, Matrix.smul_mul, Matrix.mul_smul X,
    smul_inv_smul₀ hr.ne', Matrix.mul_smul, parallelSum, smul_sub]

def middle (X T : CMatrix A) (z : ℝ) := parallelSum (X + z • (1 : CMatrix A)) T

omit [Fintype A] in
theorem shifted_pd (hx : 0 ≤ X) {z : ℝ} (hz : 0 < z) :
    (X + z • (1 : CMatrix A)).PosDef :=
  PosDef.posSemidef_add (nonneg_iff_posSemidef.mp hx) (PosDef.one.smul hz)

theorem green_middle (hx : 0 ≤ X) (T : CMatrix A) {z : ℝ} (hz : 0 < z) :
    greenGap X T z = green X z * middle X T z * green X z := by
  have hp := shifted_pd hx hz
  rw [greenGap, middle, parallelSum, green, green, Matrix.mul_sub, Matrix.sub_mul, pd_inv_mul hp,
    Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pd_inv_mul hp, Matrix.one_mul,
    Matrix.mul_assoc, pd_mul_inv hp, Matrix.mul_one, add_right_comm X]

theorem middle_mono (hx : 0 ≤ X) (ht : 0 ≤ T) {z w : ℝ} (hz : 0 < z) (h : z ≤ w) :
    middle X T z ≤ middle X T w :=
  parallelSum_mono ht (shifted_pd hx hz) (shifted_pd hx (hz.trans_le h))
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right h zero_le_one))

theorem middle_scale (hx : 0 ≤ X) (ht : 0 ≤ T) {z r : ℝ} (hz : 0 < z) (hr : 1 ≤ r) :
    middle X (r • T) (r*z) ≤ r • middle X T z := by
  have hr' := zero_lt_one.trans_le hr
  have hh := shifted_pd hx hz
  unfold middle
  rw [← parallelSum_scale (hh.add_posSemidef (nonneg_iff_posSemidef.mp ht)) hr']
  apply parallelSum_mono (smul_nonneg hr'.le ht) (shifted_pd hx (mul_pos hr' hz)) (hh.smul hr')
  rw [smul_add, smul_smul]
  exact add_le_add (le_smul_of_one_le_left hx hr) le_rfl

end StrongAdditivity
