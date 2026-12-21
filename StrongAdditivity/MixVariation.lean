import StrongAdditivity.QuadraticEntropy
import StrongAdditivity.HessianGap
import StrongAdditivity.FiniteBands
import StrongAdditivity.DirectSum

/-! # Entropy of a sum and its lower second variation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X E Z Q : CMatrix A}

def mixGain (X E : CMatrix A) := g (X + E) - g X - g E

theorem mixGain_comm (X E : CMatrix A) : mixGain X E = mixGain E X := by
  rw [mixGain,mixGain,add_comm,sub_right_comm]

theorem g_scale (hx : X.IsHermitian) (r : ℝ) :
    g (r • X) = phi r * X.trace.re + r * g X := by
  have h : r • X = (r:ℂ) • X := by ext; simp [Complex.real_smul]
  rw [h,g_smul hx]

theorem mixGain_scale (hx : X.IsHermitian) (he : E.IsHermitian) (r : ℝ) :
    mixGain (r • X) (r • E) = r * mixGain X E := by
  rw [mixGain, ← smul_add, g_scale (hx.add he), g_scale hx, g_scale he,
    Matrix.trace_add, Complex.add_re, mixGain]
  ring

theorem mixGain_flip (hx : X.IsHermitian) (he : E.IsHermitian) {r : ℝ} (hr : 0 < r) :
    mixGain E (r • X) = r * mixGain X (r⁻¹ • E) := by
  rw [← mixGain_scale hx (he.smul (show IsSelfAdjoint r⁻¹ from rfl)),
    smul_inv_smul₀ hr.ne',mixGain_comm]

theorem gVelocity_diff (X E Q : CMatrix A) :
    gVelocity (X+E) Q - gVelocity X Q = trPair (logInc X E) Q := by
  rw [gVelocity, gVelocity, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul,
    add_sub_add_right_eq_sub, logInc, trPair]

theorem mixGain_variation (hx : X.PosDef) (he : 0 ≤ E) (hz : Z.IsHermitian)
    (h : ∀ t, (parabola X Z Q t).PosDef) :
    LowerCurve (fun t => mixGain (parabola X Z Q t) E)
      (trPair (logInc X E) (Q - Z * X⁻¹ * Z)) := by
  have he' := nonneg_iff_posSemidef.mp he
  have hy := hx.add_posSemidef he'
  have ha : ∀ t, parabola X Z Q t + E = parabola (X+E) Z Q t := by
    intro t
    unfold parabola
    abel
  have hb := quadratic_g (Q := Q) hy hz
    (fun t => by rw [← ha]; exact (h t).add_posSemidef he')
  have hc := ((hb.sub (quadratic_g hx hz h)).sub (SecondCurve.const (g E))).lower
  simp only [mixGain,ha]
  apply hc.weaken
  have hd := logForm_gap hx hy (le_add_of_nonneg_right he) hz
  rw [trPair_comm (Z * X⁻¹ * Z)] at hd
  rw [trPair_sub, ← gVelocity_diff]
  unfold logInc
  linarith

theorem mixGain_flat (hx : X.PosDef) (he : 0 ≤ E) (hq : 0 ≤ Q) :
    LowerCurve (fun t : ℝ => mixGain (X + t^2 • Q) E) (trPair (logInc X E) Q) := by
  have h := mixGain_variation hx he (Z := 0) (Q := Q) isHermitian_zero (fun t => by
    rw [parabola,smul_zero,add_zero]
    exact hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg (sq_nonneg t) hq)))
  simpa only [parabola,smul_zero,add_zero,Matrix.zero_mul,sub_zero] using h

end StrongAdditivity
