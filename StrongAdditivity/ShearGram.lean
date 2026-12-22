import StrongAdditivity.ProbeMaps

/-! # Lower Gram bounds for the two probes and their adjoints -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

theorem shear_bounds (z : Parameter) :
    (1/2 : ℝ) • (1 : CMatrix Bool) ≤ (shear z)ᴴ * shear z ∧
    (shear z)ᴴ * shear z ≤ (2 : ℝ) • (1 : CMatrix Bool) := by
  let P : Matrix Bool Unit ℂ := of fun b _ => if b then 1 else 0
  let L : Matrix Bool Unit ℂ := of fun b _ => if b then -(mix z : ℂ) else 1
  have hp := (posSemidef_self_mul_conjTranspose P).nonneg
  constructor
  · have he : (shear z)ᴴ * shear z = correlation z + mix z ^ 2 • (P * Pᴴ) := by
      ext i j
      cases i <;> cases j <;>
        simp [shear,correlation,P,Matrix.mul_apply,Complex.real_smul,sq]
    rw [he]
    exact (correlation_lower z le_rfl).trans (le_add_of_nonneg_right
      (smul_nonneg (sq_nonneg _) hp))
  have he : (2:ℝ) • (1 : CMatrix Bool) - (shear z)ᴴ * shear z =
      L * Lᴴ + (1-2*mix z^2) • (P * Pᴴ) := by
    ext i j
    cases i <;> cases j <;>
      simp [shear,L,P,Matrix.mul_apply,Complex.real_smul] <;> ring
  rw [← sub_nonneg,he]
  have hr := mix_range z
  exact add_nonneg (posSemidef_self_mul_conjTranspose _).nonneg
    (smul_nonneg (by nlinarith [hr.1,hr.2]) hp)

variable {I : Type} [Fintype I] [DecidableEq I] {i k : I}
    {K : I → CMatrix Bool} {X Z R : CMatrix Bool} {a b : ℝ}

omit [DecidableEq I] in
theorem Lower.weaken (h : Lower K a) (hb : b ≤ a) : Lower K b := by
  intro D F _ _ Y l
  classical
  apply le_trans _ (h Y l)
  exact tensor_mono_left (posSemidef_self_mul_conjTranspose (K l)).nonneg
    (smul_le_smul_of_nonneg_right hb (posSemidef_self_mul_conjTranspose (Y l)).nonneg)

theorem right_conditioned (h : i ≠ k) (ho : X * Zᴴ = 0)
    (hl : (1/2:ℝ) • (1 : CMatrix Bool) ≤ R * Rᴴ)
    (hu : R * Rᴴ ≤ (2:ℝ) • (1 : CMatrix Bool)) :
    Lower (slots i k (X * R) (Z * R)) (1/4) := by
  intro D F _ _ Y l
  classical
  let V := combine (slots i k X Z) Y
  let M := slots i k X Z l
  have he : combine (slots i k (X * R) (Z * R)) Y = V * (R ⊗ₖ (1 : CMatrix F)) := by
    unfold V
    rw [combine_slots,combine_slots,Matrix.add_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one]
  rw [right_slots,Matrix.kronecker_smul,he,conjTranspose_mul V,conjTranspose_kronecker,
    conjTranspose_one,Matrix.mul_assoc V,← Matrix.mul_assoc (R ⊗ₖ _),← Matrix.mul_kronecker_mul,
    Matrix.one_mul,← Matrix.mul_assoc]
  have ht := conj_mono' (tensor_mono_right (show 0 ≤ (1 : CMatrix F) from zero_le_one) hl) V
  rw [Matrix.smul_kronecker,one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at ht
  have hi := separate_lower h ho Y l
  rw [one_smul] at hi
  have hh : M * R * (M * R)ᴴ ≤ (2:ℝ) • (M*Mᴴ) := by
    have hh' := conj_mono' hu M
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh'
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc R,← Matrix.mul_assoc]
    exact hh'
  apply le_trans _ ((smul_le_smul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1/2)).trans ht)
  apply le_trans (smul_le_smul_of_nonneg_left
    (tensor_mono_right (posSemidef_self_mul_conjTranspose (Y l)).nonneg hh) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [Matrix.smul_kronecker,smul_smul]
  norm_num [M]

theorem spot_herm (b : Bool) (x : ℝ) : (spot b x)ᴴ = spot b x := by
  ext i j
  cases b <;> cases i <;> cases j <;> simp [spot]

theorem row_lower (h : i ≠ k) (z : Parameter) :
    Lower (rowMap h z).K (1/4) :=
  Lower.weaken (separate_lower h (row_zero z)) (by norm_num)

theorem col_lower (h : i ≠ k) (z : Parameter) :
    Lower (colMap h z).K (1/4) :=
  right_lower (R := root z) h (spot_zero _ _) (by norm_num)
    (by rw [root_gram]; exact correlation_lower z (by norm_num))
    (column_gram z false) (column_gram z true)

theorem adj_row_lower (h : i ≠ k) (z : Parameter) :
    Lower (rowMap h z).adj.K (1/4) := by
  simp only [GainMap.adj,rowMap,adj_slots,row,conjTranspose_mul,spot_herm]
  apply right_conditioned h (spot_zero _ _)
  · rw [conjTranspose_conjTranspose]; exact (shear_bounds z).1
  rw [conjTranspose_conjTranspose]; exact (shear_bounds z).2

theorem adj_col_lower (h : i ≠ k) (z : Parameter) :
    Lower (colMap h z).adj.K (1/4) := by
  simp only [GainMap.adj,colMap,adj_slots]
  refine Lower.weaken (separate_lower h ?_) (by norm_num : (1/4:ℝ) ≤ 1)
  rw [conjTranspose_conjTranspose,column,column,conjTranspose_mul,spot_herm,
    Matrix.mul_assoc,← Matrix.mul_assoc (spot _ _),← spot_herm true,spot_zero,
    Matrix.zero_mul,Matrix.mul_zero]

end StrongAdditivity.IntegralProbe
