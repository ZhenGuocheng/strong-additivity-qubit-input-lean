import StrongAdditivity.EntropyOrder

/-! # Trace entropy of tensor products and a supported lower bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X Q : CMatrix A} {M : CMatrix B} {a : ℝ}

theorem trace_re_frame {Z : CMatrix A} (hz : Z.IsHermitian) :
    Z.trace.re = ∑ i, hz.eigenvalues i := by
  rw [hz.trace_eq_sum_eigenvalues,Complex.re_sum]
  rfl

theorem g_tensor (hm : M.IsHermitian) (hx : X.IsHermitian) :
    g (M ⊗ₖ X) = g M * X.trace.re + M.trace.re * g X := by
  change g (M.kronecker X) = _
  rw [g_multiset (kronecker_isHermitian M X hm hx), eigenvalueMultiset_kronecker M X hm hx,
    Multiset.map_bind, multiset_sum_bind, g_spectral hm, g_spectral hx, trace_re_frame hm,
    trace_re_frame hx]
  have h₁ : ((eigenvalueMultiset hm).map (fun r =>
      (((eigenvalueMultiset hx).map fun y => r*y).map phi).sum)).sum =
      ∑ i, ∑ j, phi (hm.eigenvalues i * hx.eigenvalues j) := by
    simp only [eigenvalueMultiset,Multiset.map_map,Finset.sum_eq_multiset_sum,Function.comp_def]
  rw [h₁]
  simp_rw [phi_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem gVelocity_scale (hx : X.PosDef) (ha : 0 < a) (Q : CMatrix A) :
    gVelocity (a • X) Q = Real.log a * Q.trace.re + gVelocity X Q := by
  rw [gVelocity, log_scale hx ha, add_assoc, Matrix.add_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, gVelocity]

theorem LowerCurve.quadratic (c r : ℝ) : LowerCurve (fun t : ℝ => c + t^2*r) r := by
  intro b hb
  exact Eventually.of_forall fun t => by
    nlinarith only [mul_le_mul_of_nonneg_left hb.le (sq_nonneg t)]

theorem g_tensor_lower (hm : 0 ≤ M) (hx : X.PosDef) (hq : 0 ≤ Q) (ha : 0 < a) :
    LowerCurve (fun t : ℝ => g ((M ⊗ₖ (a • X)) + t^2 • (M ⊗ₖ Q)))
      (g M * Q.trace.re + M.trace.re * gVelocity (a • X) Q) := by
  have hp := nonneg_iff_posSemidef.mp hm
  have hu : 0 ≤ M.trace.re := hp.trace_nonneg.1
  have he (t : ℝ) : g ((M ⊗ₖ (a • X)) + t^2 • (M ⊗ₖ Q)) =
      g M * (a • X).trace.re + t^2 * (g M * Q.trace.re) +
        M.trace.re * g (a • X + t^2 • Q) := by
    have hh := (hx.smul ha).add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg (sq_nonneg t) hq))
    rw [← Matrix.kronecker_smul, ← Matrix.kronecker_add, g_tensor hp.isHermitian hh.isHermitian,
      Matrix.trace_add,Complex.add_re,Matrix.trace_smul,Matrix.trace_smul,Complex.smul_re,
      Complex.smul_re,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [he]
  exact (LowerCurve.quadratic _ _).add ((quadratic_g_flat (hx.smul ha) hq).lower.mul_const hu)

theorem g_supported_lower {H : CMatrix (B × A)} (hm : 0 ≤ M) (hx : X.PosDef) (hq : 0 ≤ Q)
    (ha : 0 < a) (hl : (M ⊗ₖ (a • X)) ≤ H) :
    LowerCurve (fun t : ℝ => g (H + t^2 • (M ⊗ₖ Q)))
      (g M * Q.trace.re + M.trace.re * gVelocity (a • X) Q) := by
  have hp := nonneg_iff_posSemidef.mp hm
  have h₁ := (hp.kronecker (hx.smul ha).posSemidef).nonneg
  have h₂ := (hp.kronecker (nonneg_iff_posSemidef.mp hq)).nonneg
  apply (g_tensor_lower hm hx hq ha).compare
  refine Eventually.of_forall fun t => ?_
  simp only [neg_sq,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero]
  linarith [g_increment h₁ hl (smul_nonneg (sq_nonneg t) h₂)]

end StrongAdditivity
