import StrongAdditivity.HessianRelative

/-! # The cubic Taylor remainder for the trace entropy -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

theorem cubic_error {r v e T : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2) (hv : 0 ≤ v)
    (hb : v ≤ r^2*T) (hl : (1+r)⁻¹ * v/2 ≤ e) (hu : e ≤ (1-r)⁻¹ * v/2) :
    |e - v/2| ≤ r^3*T := by
  have h₁ : 1-2*r ≤ (1+r)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < 1+r)]
    nlinarith
  have h₂ : (1-r)⁻¹ ≤ 1+2*r := by
    rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-r)]
    nlinarith
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hv,mul_le_mul_of_nonneg_left hb hr]
  · linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_left hb hr]

variable {A : Type} [Fintype A] [DecidableEq A] {X D : CMatrix A}

theorem cubic_trace (hx : X.PosDef) (hd : D.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hs : r ≤ 1/2) (hl : -(r • X) ≤ D) (hu : D ≤ r • X) :
    |g (X+D) - g X - gVelocity X D - logForm X D/2| ≤ r^3 * X.trace.re := by
  have h₁ : (1-r) • X ≤ X+D := by
    rw [sub_smul,one_smul,sub_eq_add_neg]
    exact add_le_add le_rfl hl
  have h₂ : X+D ≤ (1+r) • X := by
    rw [add_smul,one_smul]
    exact add_le_add le_rfl hu
  have hp : 0 < 1-r := by linarith
  have hy := PosDef.posSemidef_add (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h₁)) (hx.smul hp)
  rw [sub_add_cancel] at hy
  obtain ⟨ha,hb⟩ := trace_taylor hx hd hy hp (by linarith) (by linarith) h₁ h₂
  exact cubic_error hr hs (logForm_nonneg hx D) (logForm_relative hx hd hl hu) ha hb

end StrongAdditivity
