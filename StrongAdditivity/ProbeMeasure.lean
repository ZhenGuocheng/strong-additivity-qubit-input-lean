import StrongAdditivity.KernelAverage
import StrongAdditivity.ProbeParameters
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The product measure and the exponential weight of the two-label probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

def parameterMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ioc (0 : ℝ) (1/2)))

instance : SFinite parameterMeasure := by unfold parameterMeasure; infer_instance

def laplace (c : ℝ) := Real.exp (-|c|)
def probeDensity (p : ℝ × ℝ) := laplace p.1

theorem laplace_integrable : Integrable laplace ∧ (∫ c, laplace c) = 2 := by
  have hl : EqOn Real.exp laplace (Iic 0) := by
    intro x hx
    rw [laplace,abs_of_nonpos (mem_Iic.mp hx),neg_neg]
  have hr : EqOn (fun x : ℝ => Real.exp (-x)) laplace (Ioi 0) := by
    intro x hx
    rw [laplace,abs_of_pos (mem_Ioi.mp hx)]
  have h₁ := (integrableOn_exp_Iic 0).congr_fun hl measurableSet_Iic
  have h₂ := (integrableOn_exp_neg_Ioi 0).congr_fun hr measurableSet_Ioi
  have hu : Iic (0:ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
  constructor
  · have h := h₁.union h₂
    rwa [hu,integrableOn_univ] at h
  have hd : Disjoint (Iic (0:ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun _ h k => (mem_Iic.mp h).not_gt (mem_Ioi.mp k)
  have ht := setIntegral_union hd measurableSet_Ioi h₁ h₂
  rw [hu,setIntegral_univ,← setIntegral_congr_fun measurableSet_Iic hl,
    ← setIntegral_congr_fun measurableSet_Ioi hr,integral_exp_Iic_zero,integral_exp_neg_Ioi_zero] at ht
  linarith

theorem probe_integrable : Integrable probeDensity parameterMeasure :=
  laplace_integrable.1.comp_fst (volume.restrict (Ioc (0:ℝ) (1/2)))

theorem probe_mass : (∫ p, probeDensity p ∂parameterMeasure) = 1 := by
  unfold parameterMeasure
  rw [integral_prod _ probe_integrable]
  have hi (c : ℝ) : (∫ r in Ioc (0:ℝ) (1/2), probeDensity (c,r)) = laplace c / 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    change (∫ _ : ℝ in (0:ℝ)..(1/2), laplace c) = _
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  simp only [hi,integral_div,laplace_integrable.2]
  norm_num

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def probeAverage (S : Parameter → GainMap I) : Average I :=
  integrate parameterMeasure probeDensity coordinates S

theorem exact_probe {S : Parameter → GainMap I} (hs : Joint S) :
    Exact (probeAverage S) := exact_integrate hs probe_integrable continuous_coordinates

omit [Fintype I] in
theorem mass_probe (S : Parameter → GainMap I) : mass (probeAverage S) = 1 := by
  simp only [mass,probeAverage,integrate,mul_one,probe_mass]

omit [Fintype I] in
theorem probe_nonneg {S : Parameter → GainMap I} {f : GainMap I → ℝ}
    (hn : ∀ s, 0 ≤ f (S s)) : 0 ≤ probeAverage S f :=
  integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (hn _))

end StrongAdditivity.IntegralProbe
