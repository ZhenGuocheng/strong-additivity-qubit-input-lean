import StrongAdditivity.FrequencyScalar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The scalar function for Hermitian dilation -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

def scalar (t x : ℝ) : ℂ := x * wave t (Real.log (x*x))

def speed (t x : ℝ) := (1 + ((2*t : ℝ) : ℂ) * Complex.I) * wave t (Real.log (x*x))

theorem scalar_deriv (t : ℝ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (scalar t) (speed t x) x := by
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h₁ := (hasDerivAt_id' x)
  have h₂ := ((h₁.mul h₁).log (mul_ne_zero hx hx)).const_mul t
  have h₃ := h₁.ofReal_comp.mul (h₂.ofReal_comp.const_mul Complex.I).cexp
  convert h₃ using 1
  · rfl
  simp only [Pi.mul_apply,speed,wave,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_ofNat,one_mul,mul_one]
  field_simp
  ring

theorem speed_norm (t x : ℝ) : ‖speed t x‖ = √(1+4*t^2) := by
  rw [speed,norm_mul,norm_wave,mul_one]
  simpa only [Complex.ofReal_one,one_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    using Complex.norm_add_mul_I 1 (2*t)

theorem scalar_norm (t x : ℝ) : ‖scalar t x‖ = |x| := by
  rw [scalar,norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem scalar_on (t : ℝ) {s : Set ℝ} (hc : Convex ℝ s) (hn : ∀ x ∈ s, x ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖scalar t x - scalar t y‖ ≤ √(1+4*t^2) * |x-y| := by
  rw [← Real.norm_eq_abs]
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (scalar_deriv t (hn z hz)).hasDerivWithinAt)
    (fun z _ => (speed_norm t z).le) hy hx

theorem scalar_lipschitz (t x y : ℝ) :
    ‖scalar t x - scalar t y‖ ≤ √(1+4*t^2) * |x-y| := by
  have hc : 1 ≤ √(1+4*t^2) := Real.one_le_sqrt.mpr (by nlinarith)
  by_cases hp : 0 < x ∧ 0 < y
  · exact scalar_on t (convex_Ioi 0) (fun _ h => ne_of_gt h) hp.1 hp.2
  by_cases hm : x < 0 ∧ y < 0
  · exact scalar_on t (convex_Iio 0) (fun _ h => ne_of_lt h) hm.1 hm.2
  apply (norm_sub_le _ _).trans
  rw [scalar_norm,scalar_norm]
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) hc)
  rcases le_total x y with h|h
  · have hx : x ≤ 0 := le_of_not_gt (fun a => hp ⟨a,a.trans_le h⟩)
    have hy : 0 ≤ y := le_of_not_gt (fun a => hm ⟨h.trans_lt a,a⟩)
    rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  have hx : 0 ≤ x := le_of_not_gt (fun a => hm ⟨a,h.trans_lt a⟩)
  have hy : y ≤ 0 := le_of_not_gt (fun a => hp ⟨a.trans_le h,a⟩)
  rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

end StrongAdditivity.Imaginary
