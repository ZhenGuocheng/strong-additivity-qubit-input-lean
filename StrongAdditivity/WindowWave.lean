import StrongAdditivity.SmoothWindow
import StrongAdditivity.TransformProduct

/-! # The cutoff wave and its first two derivatives -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

def angular (t : ℝ) := Complex.I * (↑(-t) : ℂ)
def testWave (D t x : ℝ) := (chi D x : ℂ) * wave (-t) x
def testWave₁ (D t x : ℝ) :=
  (↑(chi₁ D x) + ↑(chi D x) * angular t) * wave (-t) x
def testWave₂ (D t x : ℝ) :=
  (↑(chi₂ D x) + ↑(chi₁ D x) * angular t +
    (↑(chi₁ D x) + ↑(chi D x) * angular t) * angular t) * wave (-t) x

theorem wave_shift (t x : ℝ) :
    HasDerivAt (wave (-t)) (angular t * wave (-t) x) x := by
  have he := ((((hasDerivAt_id' x).const_mul (-t)).ofReal_comp).const_mul Complex.I).cexp
  convert he using 1
  · rfl
  simp only [angular,wave,mul_one,mul_comm]

theorem testWave_deriv (D t x : ℝ) :
    HasDerivAt (testWave D t) (testWave₁ D t x) x := by
  convert (chi_deriv D x).ofReal_comp.mul (wave_shift t x) using 1
  · rfl
  unfold testWave₁
  ring

theorem testWave_second (D t x : ℝ) :
    HasDerivAt (testWave₁ D t) (testWave₂ D t x) x := by
  have hh := (chi_second D x).ofReal_comp.add ((chi_deriv D x).ofReal_comp.mul_const (angular t))
  convert hh.mul (wave_shift t x) using 1
  · rfl
  unfold testWave₂
  simp only [Pi.add_apply]
  ring

theorem testWave_cont (D t : ℝ) : Continuous (testWave D t) :=
  continuous_iff_continuousAt.mpr fun x => (testWave_deriv D t x).continuousAt

theorem testWave₁_cont (D t : ℝ) : Continuous (testWave₁ D t) :=
  continuous_iff_continuousAt.mpr fun x => (testWave_second D t x).continuousAt

theorem testWave₂_cont (D t : ℝ) : Continuous (testWave₂ D t) := by
  unfold testWave₂
  have h := chi_cont D
  have h₁ := chi₁_cont D
  have h₂ := chi₂_cont D
  have hw := wave_cont (-t)
  fun_prop

theorem testWave_support {D : ℝ} (hd : 1 ≤ D) (t : ℝ) {x : ℝ} (h : D < |x|) :
    testWave D t x = 0 ∧ testWave₁ D t x = 0 ∧ testWave₂ D t x = 0 := by
  obtain ⟨ha,hb,hc⟩ := chi_outside hd h
  simp [testWave,testWave₁,testWave₂,ha,hb,hc]

end StrongAdditivity.IntegralProbe.Harmonic
