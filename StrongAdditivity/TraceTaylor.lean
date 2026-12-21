import StrongAdditivity.HessianScale
import StrongAdditivity.TaylorBounds

/-! # Two-sided trace entropy remainders under relative perturbations -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem deriv_g_line {X D : CMatrix A} (hx : X.IsHermitian) (hd : D.IsHermitian)
    {t : ℝ} (ht : (X + t • D).PosDef) :
    HasDerivAt (fun s : ℝ => g (X + s • D)) (gVelocity (X + t • D) D) t ∧
    HasDerivAt (fun s : ℝ => gVelocity (X + s • D) D) (logForm (X + t • D) D) t := by
  let M := fun s : ℝ => X + s • D
  have h₁ : HasDerivAt M D t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const D).const_add X
  have hh : ∀ᶠ s in 𝓝 t, (M s).IsHermitian :=
    Eventually.of_forall fun s => hx.add (hd.smul (show IsSelfAdjoint s from rfl))
  refine ⟨deriv_g h₁ ht hh, ?_⟩
  have h₂ := deriv_g_velocity (D := fun _ => D) h₁ (hasDerivAt_const t D) ht hh hd
    (hermitian_frame ht.isHermitian) ht.eigenvalues_pos
  rw [logForm, dite_eq_left ht]
  simpa [gVelocity] using h₂

omit [Fintype A] [DecidableEq A] in
theorem pd_between {X D : CMatrix A} (hx : X.PosDef) (hy : (X + D).PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (X + t • D).PosDef := by
  have he : X + t • D = (1 - t) • X + t • (X + D) := by
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [he]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, sub_zero, one_smul, zero_smul, add_zero]
    exact hx
  exact PosDef.posSemidef_add (hx.posSemidef.smul (sub_nonneg.mpr ht.2)) (hy.smul h)

theorem trace_taylor {X D : CMatrix A} (hx : X.PosDef) (hd : D.IsHermitian)
    (hy : (X + D).PosDef) {c d : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hd' : 1 ≤ d)
    (hl : c • X ≤ X + D) (hu : X + D ≤ d • X) :
    let e := g (X + D) - g X - gVelocity X D
    d⁻¹ * logForm X D / 2 ≤ e ∧ e ≤ c⁻¹ * logForm X D / 2 := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      d⁻¹ * logForm X D ≤ logForm (X + t • D) D ∧
      logForm (X + t • D) D ≤ c⁻¹ * logForm X D := by
    have he : X + t • D = (1 - t) • X + t • (X + D) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    have h₀ := hx.posSemidef.nonneg
    apply logForm_bounds hx (pd_between hx hy ht) hc (zero_lt_one.trans_le hd')
    · rw [he]
      have h := add_le_add (smul_le_smul_of_nonneg_left
        (smul_le_of_le_one_left h₀ hc') (sub_nonneg.mpr ht.2)) (smul_le_smul_of_nonneg_left hl ht.1)
      rwa [← add_smul, sub_add_cancel, one_smul] at h
    · rw [he]
      have h := add_le_add (smul_le_smul_of_nonneg_left
        (le_smul_of_one_le_left h₀ hd') (sub_nonneg.mpr ht.2)) (smul_le_smul_of_nonneg_left hu ht.1)
      rwa [← add_smul, sub_add_cancel, one_smul] at h
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    deriv_g_line hx.isHermitian hd (pd_between hx hy ht)
  have h := taylor_bounds (b := 1) zero_le_one (fun t ht => (hf t ht).1)
    (fun t ht => ⟨_,(hf t ht).2,hb t ht⟩)
  simpa only [one_pow, one_mul, zero_smul, one_smul, add_zero] using h

end StrongAdditivity
