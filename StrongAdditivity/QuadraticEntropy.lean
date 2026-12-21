import StrongAdditivity.LowerCurve
import StrongAdditivity.TraceTaylor

/-! # Second variation of a quadratic positive definite pencil -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def SecondCurve (f : ℝ → ℝ) (a : ℝ) :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt f (v t) t) ∧ HasDerivAt v (2*a) 0

variable {f h : ℝ → ℝ} {a b : ℝ}

theorem SecondCurve.lower (hf : SecondCurve f a) : LowerCurve f a := by
  obtain ⟨v,hv,he⟩ := hf
  exact LowerCurve.of_deriv (Eventually.of_forall hv) he

theorem SecondCurve.sub (hf : SecondCurve f a) (hh : SecondCurve h b) :
    SecondCurve (fun t => f t - h t) (a-b) := by
  obtain ⟨v,hv,he⟩ := hf
  obtain ⟨w,hw,hw'⟩ := hh
  exact ⟨fun t => v t - w t, fun t => (hv t).sub (hw t), by
    rw [mul_sub]; exact he.sub hw'⟩

theorem SecondCurve.const (c : ℝ) : SecondCurve (fun _ => c) 0 :=
  ⟨fun _ => 0,fun t => hasDerivAt_const t c,by rw [mul_zero]; exact hasDerivAt_const _ _⟩

theorem SecondCurve.neg (hf : SecondCurve f a) : SecondCurve (fun t => - f t) (-a) := by
  simpa only [zero_sub] using (SecondCurve.const 0).sub hf

variable {A : Type} [Fintype A] [DecidableEq A] {X Z Q : CMatrix A}

def parabola (X Z Q : CMatrix A) (t : ℝ) := X + t • Z + t^2 • Q

omit [Fintype A] [DecidableEq A] in
@[simp] theorem parabola_zero (X Z Q : CMatrix A) : parabola X Z Q 0 = X := by simp [parabola]

theorem deriv_parabola (X Z Q : CMatrix A) (t : ℝ) :
    HasDerivAt (parabola X Z Q) (Z + (2*t) • Q) t := by
  simpa [parabola] using! (((hasDerivAt_id' t).smul_const Z).const_add X).add
    (((hasDerivAt_id' t).pow 2).smul_const Q)

theorem quadratic_g (_hx : X.PosDef) (hz : Z.IsHermitian)
    (h : ∀ t, (parabola X Z Q t).PosDef) :
    SecondCurve (fun t => g (parabola X Z Q t)) (gVelocity X Q + logForm X Z / 2) := by
  let D := fun t : ℝ => Z + (2*t) • Q
  have he : D 0 = Z := by simp [D]
  refine ⟨fun t => gVelocity (parabola X Z Q t) (D t), fun t =>
    deriv_g (deriv_parabola X Z Q t) (h t) (Eventually.of_forall fun s => (h s).isHermitian),?_⟩
  have hv : HasDerivAt D ((2:ℝ) • Q) 0 := by
    simpa only [D,mul_one] using! ((((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const Q).const_add Z)
  have hd : HasDerivAt (parabola X Z Q) (D 0) 0 := deriv_parabola X Z Q 0
  have ha := deriv_g_velocity hd hv (h 0) (Eventually.of_forall fun s => (h s).isHermitian)
    (by rw [he]; exact hz) (hermitian_frame (h 0).isHermitian) (h 0).eigenvalues_pos
  rw [← logForm_frame (h 0) (hermitian_frame (h 0).isHermitian) (h 0).eigenvalues_pos,
    parabola_zero, he] at ha
  have hm : gVelocity X ((2:ℝ) • Q) = 2 * gVelocity X Q := by
    rw [gVelocity, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, gVelocity]
  rw [hm, show logForm X Z + 2 * gVelocity X Q =
    2 * (gVelocity X Q + logForm X Z / 2) by ring] at ha
  exact ha

theorem quadratic_g_flat (hx : X.PosDef) (hq : 0 ≤ Q) :
    SecondCurve (fun t : ℝ => g (X + t^2 • Q)) (gVelocity X Q) := by
  have h := quadratic_g (Z := 0) (Q := Q) hx isHermitian_zero (fun t => by
    rw [parabola,smul_zero,add_zero]
    exact hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg (sq_nonneg t) hq)))
  have he : logForm X 0 = 0 := by
    simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using logForm_smul hx 0 X
  simpa only [parabola,smul_zero,add_zero,he,zero_div] using h

end StrongAdditivity
