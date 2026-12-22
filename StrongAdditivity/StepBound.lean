import StrongAdditivity.PenaltyTails
import StrongAdditivity.LinkPenalty

/-! # An integrable majorant for the gradient of both ordered penalties -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {r c δ : ℝ}

theorem flip_bound (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 ≤ c) :
    r * Real.log (1 + r⁻¹*c) ≤ c*r + 2*√r := by
  have he : 1+r⁻¹*c = (r+c)/r := by field_simp
  rw [he,Real.log_div (by positivity) hr.ne',mul_sub]
  have hl : Real.log (r+c) ≤ c := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < r+c)]
  have hs := (neg_le_abs (phi r)).trans (phi_root hr hr')
  unfold phi at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hl hr.le]

theorem step_norm (hx : X.PosDef) (he : 0 ≤ E) (hr : r ∈ Ioc (0:ℝ) 1)
    (hc : 0 ≤ c) (hle : E ≤ c • X) :
    ‖linkStep X E r‖ ≤ (2*c+2)*√r := by
  have h₀ := linkStep_order hx he hr.1
  have hu : r • E ≤ (r*c) • X := by rw [mul_smul]; exact smul_le_smul_of_nonneg_left hle hr.1.le
  have h₁ := logInc_upper hx (smul_nonneg hr.1.le he) (mul_nonneg hr.1.le hc) hu
  have hp : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.1.le
  have hz : 0 < 1 + r⁻¹*c := by positivity
  have he' : X + r⁻¹ • E ≤ (1 + r⁻¹*c) • X := by
    rw [add_smul,one_smul,mul_smul]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left hle hp)
  have hg := log_order (hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg hp he))) he'
  rw [log_scale hx hz] at hg
  have h₂ : logInc X (r⁻¹ • E) ≤ Real.log (1+r⁻¹*c) • (1 : CMatrix A) :=
    sub_le_iff_le_add.mpr hg
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (h₀.1.trans h₀.2),
    Algebra.algebraMap_eq_smul_one]
  apply (add_le_add h₁ (smul_le_smul_of_nonneg_left h₂ hr.1.le)).trans
  rw [smul_smul,← add_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have hb : r ≤ √r := Real.le_sqrt_of_sq_le (pow_le_of_le_one hr.1.le hr.2 (by decide))
  linarith only [flip_bound hr.1 hr.2 hc,mul_le_mul_of_nonneg_left hb hc]

theorem relative_floor (hδ : 0 < δ) (hx : δ • (1 : CMatrix A) ≤ X) (he : 0 ≤ E) :
    E ≤ (‖E‖/δ) • X := by
  have hu := (CStarAlgebra.norm_le_iff_le_algebraMap E (norm_nonneg E) he).mp le_rfl
  rw [Algebra.algebraMap_eq_smul_one] at hu
  exact hu.trans ((by rw [smul_smul,div_mul_cancel₀ _ hδ.ne'] :
    ‖E‖ • (1 : CMatrix A) ≤ (‖E‖/δ) • δ • (1 : CMatrix A)).trans
      (smul_le_smul_of_nonneg_left hx (by positivity)))

end StrongAdditivity.IntegralProbe
