import StrongAdditivity.TraceDerivative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The scalar amplitude and phase curves -/

noncomputable section
namespace StrongAdditivity
open Complex

def ampRate (p r : ℝ) := r / (2 * p)
def ampSpeed (p r : ℝ) := √p * ampRate p r
def ampAccel (p r : ℝ) := -(ampSpeed p r * ampRate p r)

theorem deriv_sqrt_speed {p : ℝ → ℝ} {r t : ℝ}
    (h : HasDerivAt p r t) (hp : 0 < p t) :
    HasDerivAt (fun s => √(p s)) (ampSpeed (p t) r) t := by
  have he : ampSpeed (p t) r = r / (2 * √(p t)) := by
    unfold ampSpeed ampRate
    have hs := Real.sqrt_pos.mpr hp
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  rw [he]
  exact h.sqrt hp.ne'

theorem deriv_ampSpeed {p : ℝ → ℝ} {r t : ℝ}
    (h : HasDerivAt p r t) (hp : 0 < p t) :
    HasDerivAt (fun s => ampSpeed (p s) r) (ampAccel (p t) r) t := by
  have hr : HasDerivAt (fun s => ampRate (p s) r)
      (-(2 * ampRate (p t) r ^ 2)) t := by
    have hh := (hasDerivAt_const t r).div (h.const_mul 2) (by positivity : 2 * p t ≠ 0)
    convert! hh using 1
    unfold ampRate
    field_simp
    ring
  have hh := (deriv_sqrt_speed h hp).mul hr
  convert! hh using 1
  simp only [ampAccel, ampSpeed]
  ring

theorem ampSpeed_sq (r : ℝ) {p : ℝ} (hp : 0 < p) :
    4 * ampSpeed p r ^ 2 = r ^ 2 / p := by
  rw [ampSpeed, mul_pow, Real.sq_sqrt hp.le, ampRate]
  field_simp
  ring

def rotateAmp (a : ℂ) (u t : ℝ) : ℂ := a * Complex.exp (t * (I * (u : ℂ)))

def rotateSpeed (a : ℂ) (u t : ℝ) : ℂ := rotateAmp a u t * (I * (u : ℂ))

@[simp] theorem rotate_zero (a : ℂ) (u : ℝ) : rotateAmp a u 0 = a := by simp [rotateAmp]

@[simp] theorem rotate_norm (a : ℂ) (u t : ℝ) :
    Complex.normSq (rotateAmp a u t) = Complex.normSq a := by
  simp [rotateAmp, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re]

theorem rotate_deriv (a : ℂ) (u t : ℝ) :
    HasDerivAt (rotateAmp a u) (rotateSpeed a u t) t := by
  have hh := (((hasDerivAt_id' t).ofReal_comp.mul_const (I * (u : ℂ))).cexp).const_mul a
  simpa only [rotateSpeed, rotateAmp, Complex.ofReal_one, one_mul, mul_assoc] using! hh

theorem rotate_speed_zero (a : ℂ) (p r : ℝ) :
    rotateSpeed (a * (√p : ℂ)) (ampRate p r) 0 = I * (a * (ampSpeed p r : ℂ)) := by
  rw [rotateSpeed, rotate_zero, ampSpeed, Complex.ofReal_mul]
  ring

theorem rotate_accel (a : ℂ) (p r : ℝ) :
    HasDerivAt (rotateSpeed (a * (√p : ℂ)) (ampRate p r))
      (a * (ampAccel p r : ℂ)) 0 := by
  have hh := (rotate_deriv (a * (√p : ℂ)) (ampRate p r) 0).mul_const (I * (ampRate p r : ℂ))
  convert! hh using 1
  rw [rotate_speed_zero, ampAccel, Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination -a * (ampSpeed p r : ℂ) * (ampRate p r : ℂ) * Complex.I_mul_I

end StrongAdditivity
