import StrongAdditivity.WindowWaveBound

/-! # The mass lost outside the central plateau of the cutoff -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real Frequency

def leftTail (D x : ℝ) := exp (-|x-(D-1)|/4)
def rightTail (D x : ℝ) := exp (-|x+(D-1)|/4)

def lostWeight (D t x : ℝ) := wave (-t) x - testWave D t x

theorem lostWeight_cont (D t : ℝ) : Continuous (lostWeight D t) :=
  (wave_cont (-t)).sub (testWave_cont D t)

theorem lostWeight_bound {D : ℝ} (hd : 1 ≤ D) (t x : ℝ) :
    ‖lostWeight D t x‖ * exp (-|x|/4) ≤
      exp ((1-D)/4) * (leftTail D x + rightTail D x) := by
  have he : ‖lostWeight D t x‖ = 1-chi D x := by
    rw [lostWeight,testWave,← one_sub_mul,norm_mul,norm_wave,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (chi_range hd x).2)]
  have hl : 0 < leftTail D x := exp_pos _
  have hr : 0 < rightTail D x := exp_pos _
  rw [he]
  by_cases hx : |x| ≤ D-1
  · rw [chi_inside hx,sub_self,zero_mul]
    positivity
  apply (mul_le_of_le_one_left (exp_pos _).le
    (sub_le_self _ (chi_range hd x).1)).trans
  rcases lt_abs.mp (lt_of_not_ge hx) with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.le)
      (exp_pos _).le)
    rw [leftTail,← exp_add,abs_of_nonneg (show 0 ≤ x by linarith),
      abs_of_nonneg (sub_nonneg.mpr h.le),exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl.le)
    (exp_pos _).le)
  rw [rightTail,← exp_add,abs_of_nonpos (show x ≤ 0 by linarith),
    abs_of_nonpos (show x+(D-1) ≤ 0 by linarith),exp_le_exp]
  linarith

theorem cutoff_mass (D : ℝ) :
    Integrable (fun x => leftTail D x + rightTail D x) ∧
    (∫ x, leftTail D x + rightTail D x) = 16 := by
  let f : ℝ → ℝ := fun x => exp (-|x|/4)
  obtain ⟨hi,he⟩ := exp_mass (show (0:ℝ) < 4 by norm_num)
  have hl : Integrable (leftTail D) := hi.comp_sub_right (D-1)
  have hr : Integrable (rightTail D) := hi.comp_add_right (D-1)
  refine ⟨hl.add hr,?_⟩
  rw [integral_add hl hr]
  change (∫ x, f (x-(D-1))) + (∫ x, f (x+(D-1))) = _
  rw [integral_sub_right_eq_self,integral_add_right_eq_self]
  dsimp [f]
  rw [he]
  norm_num

end StrongAdditivity.IntegralProbe.Harmonic
