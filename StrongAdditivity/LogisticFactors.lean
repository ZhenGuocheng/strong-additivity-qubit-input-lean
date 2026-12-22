import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Logistic factors for the two Fourier multipliers -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

def bell (x : ℝ) := exp (x/2) / (1+exp x)
def logistic (x : ℝ) := sigmoid x * (1-sigmoid x)

theorem logistic_deriv (x : ℝ) : HasDerivAt sigmoid (logistic x) x := hasDerivAt_sigmoid x

theorem sigmoid_fraction (x : ℝ) : sigmoid x = exp x / (1+exp x) := by
  rw [sigmoid_def,exp_neg]
  field_simp
  ring

theorem sigmoid_complement (x : ℝ) : 1-sigmoid x = (1+exp x)⁻¹ := by
  rw [← sigmoid_neg,sigmoid_def,neg_neg]

theorem sigmoid_logs (x : ℝ) : log (sigmoid x) - log (1-sigmoid x) = x := by
  rw [← log_div (sigmoid_pos x).ne' (sub_pos.mpr (sigmoid_lt_one x)).ne',sigmoid_complement,
    sigmoid_fraction,div_inv_eq_mul,div_mul_cancel₀ _ (by positivity),log_exp]

theorem logistic_pos (x : ℝ) : 0 < logistic x :=
  mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))

theorem logistic_even (x : ℝ) : logistic (-x) = logistic x := by
  rw [logistic,logistic,sigmoid_neg,sub_sub_cancel,mul_comm]

theorem bell_pos (x : ℝ) : 0 < bell x := by unfold bell; positivity

theorem bell_sq (x : ℝ) : bell x ^ 2 = logistic x := by
  rw [bell,div_pow,sq,← exp_add,show x/2+x/2=x by ring,logistic,
    sigmoid_complement,sigmoid_fraction]
  field_simp

theorem bell_even (x : ℝ) : bell (-x) = bell x :=
  (sq_eq_sq₀ (bell_pos _).le (bell_pos _).le).mp (by rw [bell_sq,bell_sq,logistic_even])

theorem bell_cont : Continuous bell := by
  unfold bell
  exact (by fun_prop : Continuous (fun x : ℝ => exp (x/2))).div (by fun_prop) (by intro; positivity)

theorem logistic_cont : Continuous logistic := continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sigmoid_substitution (f : ℝ → V) :
    (∫ t in Ioo (0:ℝ) 1, f t) = ∫ x : ℝ, logistic x • f (sigmoid x) := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (logistic_deriv x).hasDerivWithinAt) sigmoid_injective.injOn f
  simpa only [image_univ,range_sigmoid,setIntegral_univ,abs_of_pos (logistic_pos _)] using h

theorem sigmoid_integrability (f : ℝ → V) :
    IntegrableOn f (Ioo (0:ℝ) 1) ↔ Integrable (fun x : ℝ => logistic x • f (sigmoid x)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (logistic_deriv x).hasDerivWithinAt) sigmoid_injective.injOn f
  simpa only [image_univ,range_sigmoid,integrableOn_univ,abs_of_pos (logistic_pos _)] using h

end StrongAdditivity.IntegralProbe.Harmonic
