import StrongAdditivity.DefectIntegrable

/-! # Cauchy–Schwarz on the symmetric frequency window -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {D δ C P : ℝ} {f : ℝ → ℝ} {q : Parameter → ℝ}

def windowInt (D : ℝ) (f : ℝ → ℝ) := ∫ t in Ioc (-D) D, f t

theorem window_cs (hd : 0 < D) (hf : Continuous f) :
    windowInt D f ^ 2 ≤ (2*D) * windowInt D (fun t => f t ^ 2) := by
  let b := windowInt D f
  let a := 2*D
  let s := Ioc (-D) D
  have hp : 0 < a := by unfold a; positivity
  have hh : IntegrableOn f s := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun t => f t ^ 2) s :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : 0 ≤ ∫ x in s, a^2 * (f x)^2 - (2*a*b)*f x + b^2 :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (a*f x-b)]
  have hm : volume.real s = a := by
    unfold s a
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have h₁ := hi.integrable.const_mul (a^2)
  have h₂ := hh.integrable.const_mul (2*a*b)
  have h₃ : Integrable (fun x => a^2 * (f x)^2 - (2*a*b)*f x) (volume.restrict s) := h₁.sub h₂
  rw [integral_add h₃ (integrable_const (b^2)),integral_sub h₁ h₂,integral_const_mul,
    integral_const_mul,setIntegral_const,hm,smul_eq_mul] at he
  change 0 ≤ a^2 * windowInt D (fun x => f x ^ 2) - (2*a*b)*b + a*b^2 at he
  change b^2 ≤ a * _
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

end StrongAdditivity.IntegralProbe
