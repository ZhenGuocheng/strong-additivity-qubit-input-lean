import StrongAdditivity.HilbertSchmidt
import StrongAdditivity.LogShift
import StrongAdditivity.GramCurve
import StrongAdditivity.Gain
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Directional derivatives without a rank assumption -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem velocity_realPart (P : CMatrix A) (X Z : Matrix A B ℂ) :
    gVelocity P (realPart (Z * Xᴴ)) = 2 * ip (cfc Real.log P * X + X) Z := by
  let R := cfc Real.log P + 1
  have hr : R.IsHermitian := (show (cfc Real.log P).IsHermitian from
    IsSelfAdjoint.cfc).add isHermitian_one
  have h : (R * (Z * Xᴴ)ᴴ).trace.re = (R * (Z * Xᴴ)).trace.re := by
    rw [Matrix.trace_mul_comm]
    simpa only [Matrix.conjTranspose_mul, hr.eq, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_re] using
      congrArg Complex.re (Matrix.trace_conjTranspose (R * (Z * Xᴴ)))
  have hm : cfc Real.log P * X + X = R * X := by unfold R; rw [ Matrix.add_mul, Matrix.one_mul]
  rw [hm, gVelocity, realPart, Matrix.mul_add, Matrix.trace_add, Complex.add_re, h,
    ip, hsInner, Matrix.conjTranspose_mul, hr.eq, Matrix.mul_assoc Xᴴ, Matrix.trace_mul_comm Xᴴ (R * Z),
    Matrix.mul_assoc R, two_mul]

omit [DecidableEq B] in
theorem uniform_regSpeed (X : ℝ → Matrix A B ℂ) (Z : Matrix A B ℂ) :
    TendstoUniformly (fun ε t => regSpeed ε (X t) Z)
      (fun t => 2 * ip (gamma (X t) + X t) Z) (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hl : Tendsto (fun ε : ℝ => 2 * √(ε * Fintype.card A) * HS Z) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun ε : ℝ => 2 * √(ε * Fintype.card A) * HS Z)
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)
    simpa [ContinuousWithinAt] using h
  filter_upwards [hl.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with ε he hp t
  have hp' : 0 < ε := hp
  rw [dist_comm, Real.dist_eq, regSpeed, velocity_realPart, ← mul_sub, ip_comm _ Z,
    ip_comm (gamma _ + _) Z, ← ip_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply lt_of_le_of_lt _ he
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [ip_comm]
  refine (ip_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (HS_nonneg _))
  rw [HS_sqrt]
  exact Real.sqrt_le_sqrt (gamma_reg (X t) hp')

theorem deriv_G_line (X Z : Matrix A B ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G (X + s • Z))
      (2 * ip (gamma (X + t • Z) + (X + t • Z)) Z) t := by
  let M := fun s : ℝ => X + s • Z
  refine hasDerivAt_of_tendstoUniformly (f := fun ε s => regG ε (M s))
    (g := fun s => G (M s)) (uniform_regSpeed M Z) ?_ ?_ t
  · filter_upwards [self_mem_nhdsWithin] with ε he s
    have hd : HasDerivAt M Z s := by
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const Z).const_add X
    exact deriv_regG he hd
  · intro s
    have hh (ε : ℝ) : (regGram ε (M s)).IsHermitian :=
      (posSemidef_self_mul_conjTranspose _).isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint ε from rfl))
    have hc : Continuous (fun ε => g (regGram ε (M s))) :=
      continuous_g_hermitian (by unfold regGram; fun_prop) hh
    have he : regG 0 (M s) = G (M s) := by simp [regG, regGram, G]
    rw [← he]
    exact hc.continuousWithinAt

end StrongAdditivity
