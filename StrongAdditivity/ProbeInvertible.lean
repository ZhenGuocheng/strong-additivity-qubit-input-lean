import StrongAdditivity.ProbeLabels

/-! # Invertibility on both label spaces at every finite relative scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem unit_of_inverse {X Z : CMatrix A} (h : X * Z = 1) : IsUnit X :=
  isUnit_of_mul_isUnit_left (y := Z) (h.symm ▸ (isUnit_one : IsUnit (1 : CMatrix A)))

theorem unit_scale {X : CMatrix A} (h : IsUnit X) {c : ℝ} (hc : 0 < c) :
    IsUnit (c • X) := by
  apply unit_of_inverse (Z := c⁻¹ • X⁻¹)
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem unit_labels {f : B → CMatrix A} (h : ∀ i, IsUnit (f i)) : IsUnit (labelOp f) := by
  apply unit_of_inverse (Z := labelOp (fun i => (f i)⁻¹))
  rw [labelOp_mul]
  have he (i : B) : f i * (f i)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h i))
  simp_rw [he]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [h,labelOp,Matrix.one_apply]

theorem unit_tensor {X : CMatrix B} (h : IsUnit X) :
    IsUnit (X ⊗ₖ (1 : CMatrix A)) := by
  apply unit_of_inverse (Z := X⁻¹ ⊗ₖ (1 : CMatrix A))
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),one_kronecker_one]

theorem gram_positive {X : CMatrix A} (h : IsUnit X) : (X * Xᴴ).PosDef := by
  apply (posSemidef_self_mul_conjTranspose _).posDef_iff_isUnit.mpr
  exact h.mul h.star

theorem unit_root (z : Parameter) : IsUnit (root z) := by
  apply isUnit_of_mul_isUnit_left (y := (root z)ᴴ)
  rw [root_gram]
  exact (pd_of_lower (by norm_num : (0:ℝ) < 1/2) (correlation_lower z le_rfl)).isUnit

theorem unit_shear (z : Parameter) : IsUnit (shear z) := by
  let V : CMatrix Bool := of fun i j =>
    if i = j then 1 else if i then 0 else -(mix z : ℂ)
  apply unit_of_inverse (Z := V)
  ext i j
  cases i <;> cases j <;> simp [V,shear,Matrix.mul_apply]

end StrongAdditivity.IntegralProbe
