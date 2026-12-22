import StrongAdditivity.ProbeWeights

/-! # Integrating the normalized gain and its quadratic correction -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def weighted (f : Parameter → ℝ) :=
  ∫ p, probeDensity p * f (coordinates p) ∂parameterMeasure

def iterated (f : Parameter → ℝ) :=
  ∫ c : ℝ, Real.exp (-|c|) * (∫ r in Ioc (0:ℝ) (1/2), f (coordinates (c,r)))

theorem product_integral {f : Parameter → ℝ}
    (hi : Integrable (fun p => probeDensity p * f (coordinates p)) parameterMeasure) :
    weighted f = iterated f := by
  unfold weighted parameterMeasure
  rw [integral_prod _ hi]
  simp only [probeDensity,laplace,integral_const_mul,iterated]

variable {S : Parameter → GainMap I} (hs : Joint S) (hq : Continuous fun z => (S z).q)
    (Y : I → CMatrix A)

def meanCharge (S : Parameter → GainMap I) (i : I) := weighted fun z => (S z).q i

include hq in
omit [Fintype I] in
theorem charge_integrable (i : I) :
    Integrable (fun p => probeDensity p * (S (coordinates p)).q i) parameterMeasure :=
  integrate_compact probe_integrable continuous_coordinates ((continuous_apply i).comp hq)

include hq in
omit [Fintype I] [DecidableEq A] in
theorem energy_integrable (i : I) :
    Integrable (fun p => probeDensity p * (S (coordinates p)).q i * hsSq (Y i))
      parameterMeasure := (charge_integrable hq i).mul_const _

include hs hq in
theorem probe_gain :
    let f := fun z => unscaled (S z) Y
    Integrable (fun p => probeDensity p * f (coordinates p)) parameterMeasure ∧
    iterated f = 4 * value (probeAverage S) Y + phi 4 * ∑ i, meanCharge S i * hsSq (Y i) := by
  dsimp only
  have hg := value_integrable hs probe_integrable continuous_coordinates Y
  have hv := (hg.const_mul 4)
  have ha : Integrable (fun p => ∑ i, probeDensity p * (S (coordinates p)).q i * hsSq (Y i))
      parameterMeasure := integrable_finsetSum _ fun i _ => energy_integrable hq Y i
  have he (p : ℝ × ℝ) : probeDensity p * unscaled (S (coordinates p)) Y =
      4 * (probeDensity p * (S (coordinates p)).value Y) +
      phi 4 * (∑ i, probeDensity p * (S (coordinates p)).q i * hsSq (Y i)) := by
    rw [unscaled_eq]
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  have hi : Integrable (fun p => probeDensity p * unscaled (S (coordinates p)) Y)
      parameterMeasure := by
    simp only [he]
    exact hv.add (ha.const_mul _)
  refine ⟨hi,?_⟩
  rw [← product_integral (f := fun z => unscaled (S z) Y) hi]
  simp only [weighted,he,integral_add hv (ha.const_mul (phi 4)),integral_const_mul,
    integral_finsetSum _ (fun i _ => energy_integrable hq Y i),integral_mul_const,
    meanCharge,value,probeAverage,integrate]

end StrongAdditivity.IntegralProbe
