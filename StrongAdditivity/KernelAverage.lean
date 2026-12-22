import StrongAdditivity.KernelDomination
import StrongAdditivity.ContinuousProbes

/-! # Disintegration of the test into its weighted finite differences -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {U X : Type} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {weight : X → ℝ} {param : X → U}
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {S : U → GainMap I}

def integrate (μ : Measure X) (weight : X → ℝ) (param : X → U) (S : U → GainMap I) :
    Average I := fun f => ∫ x, weight x * f (S (param x)) ∂μ

variable (hs : Joint S) (hw : Integrable weight μ) (hp : Continuous param)
include hs hw hp

theorem value_integrable (Y : I → CMatrix A) :
    Integrable (fun x => weight x * (S (param x)).value Y) μ :=
  integrate_compact hw hp (Joint.fixed hs Y)

theorem integrated_flux (T : Trial I A) :
    T.flux (integrate μ weight param S) =
      fun t => ∫ x, weight x * (S (param x)).flux T.Y T.D T.h t ∂μ := by
  funext t
  have h₁ := value_integrable hs hw hp (trialTuple T.Y T.D (copyScale t) T.h)
  have h₂ := (value_integrable hs hw hp T.Y).const_mul (1 + Real.exp t)
  have he (x : X) : weight x * (S (param x)).flux T.Y T.D T.h t =
      (weight x * (S (param x)).value (trialTuple T.Y T.D (copyScale t) T.h) -
        (1+Real.exp t) * (weight x * (S (param x)).value T.Y)) / T.h^2 := by
    unfold GainMap.flux
    ring
  simp only [he,integral_div,integral_sub h₁ h₂,integral_const_mul,Trial.flux,value,integrate]

variable [SFinite μ]

theorem area_integrable (T : Trial I A) (hr : 0 ≤ T.R) :
    Integrable (fun x => weight x * (S (param x)).area T.Y T.D T.h T.R) μ ∧
    IntervalIntegrable (T.flux (integrate μ weight param S)) volume (-T.R) T.R ∧
    (∫ x, weight x * (S (param x)).area T.Y T.D T.h T.R ∂μ) =
      ∫ t in (-T.R)..T.R, T.flux (integrate μ weight param S) t := by
  rw [integrated_flux hs hw hp T]
  exact swap_window hw hp (Joint.flux hs T) hr

theorem test_integrable (T : Trial I A) (hr : 0 ≤ T.R) :
    Integrable (fun x => weight x * T.test (S (param x))) μ ∧
    integrate μ weight param S T.test = T.result (integrate μ weight param S) := by
  obtain ⟨ha,_,hb⟩ := area_integrable hs hw hp T hr
  have hv := value_integrable hs hw hp T.Y
  have ht := value_integrable hs hw hp (stepBlocks T.Y T.Z T.h)
  have h₁ : Integrable (fun x => weight x * T.slack +
      2 * (weight x * (S (param x)).area T.Y T.D T.h T.R)) μ :=
    (hw.mul_const T.slack).add (ha.const_mul 2)
  have h₂ : Integrable (fun x => (weight x * (S (param x)).value (stepBlocks T.Y T.Z T.h) -
      weight x * (S (param x)).value T.Y) / T.h) μ := (ht.sub hv).div_const T.h
  have he (x : X) : weight x * T.test (S (param x)) =
      weight x * T.slack + 2 * (weight x * (S (param x)).area T.Y T.D T.h T.R) +
        (weight x * (S (param x)).value (stepBlocks T.Y T.Z T.h) -
          weight x * (S (param x)).value T.Y) / T.h := by
    unfold Trial.test
    ring
  constructor
  · simp only [he]
    exact h₁.add h₂
  change (∫ x, weight x * T.test (S (param x)) ∂μ) = _
  simp only [he,integral_add h₁ h₂,integral_add (hw.mul_const T.slack) (ha.const_mul 2),
    integral_mul_const,integral_const_mul,integral_div,integral_sub ht hv,hb,Trial.result]
  simp only [mass,integrate,value,mul_one]
  ring

theorem exact_integrate : Exact (integrate μ weight param S) := by
  intro D _ _ T hr
  exact ⟨(area_integrable hs hw hp T hr).2.1,(test_integrable hs hw hp T hr).2⟩

end StrongAdditivity.IntegralProbe
