import StrongAdditivity.LogResolvent

/-! # Finite differences and order estimates for logarithmic resolvents -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]
variable {X Y : CMatrix A} {t : ℝ}

def resDiff (X Y : CMatrix A) (t : ℝ) := logRes Y t * (Y - X) * logRes X t

omit [Fintype A] in
theorem logBlend_sub (X Y : CMatrix A) (t : ℝ) :
    logBlend Y t - logBlend X t = t • (Y - X) := by
  rw [logBlend, logBlend, add_sub_add_left_eq_sub, smul_sub]

theorem logRes_gap (hx : X.PosDef) (hy : Y.PosDef) (ht : t ∈ Icc (0 : ℝ) 1) :
    logRes X t - logRes Y t = t • resDiff X Y t := by
  rw [resDiff, ← Matrix.smul_mul, ← Matrix.mul_smul, ← logBlend_sub,
    Matrix.mul_sub, Matrix.sub_mul, logRes, logRes, pd_inv_mul (logBlend_pd hy ht),
    Matrix.one_mul, Matrix.mul_assoc, pd_mul_inv (logBlend_pd hx ht), Matrix.mul_one]

theorem resDiff_lower (hx : X.PosDef) (hy : Y.PosDef) (ht : t ∈ Icc (0 : ℝ) 1) :
    logRes Y t * (Y - X) * logRes Y t ≤ resDiff X Y t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h, resDiff, logRes, logBlend]
  have hp := inv_gap (logBlend_pd hx ht) (logBlend_pd hy ht)
  rw [logBlend_sub, Matrix.mul_smul, Matrix.smul_mul, ← logRes, ← logRes, logRes_gap hx hy ht] at hp
  exact (smul_le_smul_iff_of_pos_left h).mp hp

theorem resDiff_nonneg (hx : X.PosDef) (hy : Y.PosDef) (h : X ≤ Y)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ resDiff X Y t := by
  refine le_trans ?_ (resDiff_lower hx hy ht)
  simpa only [(logRes_pd hy ht).isHermitian.eq] using
    ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same (logRes Y t)).nonneg

theorem logRes_bound (hx : X.PosDef) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • logRes X t ≤ X⁻¹ := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, zero_smul]
    exact hx.inv.posSemidef.nonneg
  have he : t • X ≤ logBlend X t :=
    le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
  have hi := pd_inv_antitone (hx.smul h) (logBlend_pd hx ht) he
  have heq : (t • X)⁻¹ = t⁻¹ • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ h.ne', pd_inv_mul hx]
  rw [heq] at hi
  simpa only [logRes, smul_inv_smul₀ h.ne'] using smul_le_smul_of_nonneg_left hi h.le

end StrongAdditivity
