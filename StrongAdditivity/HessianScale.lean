import StrongAdditivity.HessianOrder

/-! # Scaling the reference and the perturbation in the entropy Hessian -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

theorem dslope_log_scale {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    dslope Real.log (c*x) (c*y) = c⁻¹ * dslope Real.log x y := by
  by_cases h : y = x
  · subst y
    rw [dslope_same, dslope_same, (Real.hasDerivAt_log (mul_pos hc hx).ne').deriv,
      (Real.hasDerivAt_log hx.ne').deriv, mul_inv]
  · have hne : c * y ≠ c * x := mt (mul_left_cancel₀ hc.ne') h
    rw [dslope_of_ne _ hne, dslope_of_ne _ h, slope_def_field, slope_def_field,
      Real.log_mul hc.ne' hx.ne', Real.log_mul hc.ne' hy.ne', add_sub_add_left_eq_sub,
      ← mul_sub, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring

variable {A : Type} [Fintype A] [DecidableEq A]

theorem logForm_rescale {X : CMatrix A} (hx : X.PosDef) {r : ℝ} (hr : 0 < r) (D : CMatrix A) :
    logForm (r • X) D = r⁻¹ * logForm X D := by
  let h := hx.isHermitian
  have he : inFrame h.eigenvectorUnitary (r • X) =
      realDiag (fun i => r * h.eigenvalues i) := by
    rw [inFrame_smul, hermitian_frame h]
    ext i j
    by_cases hij : i = j <;> simp [hij, realDiag, Complex.real_smul]
  rw [logForm_frame (hx.smul hr) he (fun i => mul_pos hr (hx.eigenvalues_pos i)),
    logForm_frame hx (hermitian_frame h) hx.eigenvalues_pos]
  simp only [gHessian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dslope_log_scale (hx.eigenvalues_pos j) (hx.eigenvalues_pos i) hr, mul_assoc]

theorem logForm_smul {X : CMatrix A} (hx : X.PosDef) (r : ℝ) (D : CMatrix A) :
    logForm X (r • D) = r^2 * logForm X D := by
  simp only [logForm, dite_eq_left hx, gHessian, Finset.mul_sum, inFrame_smul, Matrix.smul_apply,
    Complex.real_smul, map_mul, Complex.normSq_ofReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem logForm_bounds {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hl : c • X ≤ Y) (hu : Y ≤ d • X) (D : CMatrix A) :
    d⁻¹ * logForm X D ≤ logForm Y D ∧ logForm Y D ≤ c⁻¹ * logForm X D := by
  rw [← logForm_rescale hx hd, ← logForm_rescale hx hc]
  exact ⟨logForm_antitone hy (hx.smul hd) hu D, logForm_antitone (hx.smul hc) hy hl D⟩

end StrongAdditivity
