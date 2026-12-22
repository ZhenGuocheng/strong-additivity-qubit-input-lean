import StrongAdditivity.CutoffParts
import StrongAdditivity.LinkMultiplier
import StrongAdditivity.FourierMultipliers

/-! # Two weights and a common translated Fourier convention -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Frequency Harmonic Regulation.Samples
open Set

def outputKernel (m : LinkKind) : ℝ → ℝ :=
  match m with
  | .row => secondKernel
  | .col => psi

def fourierWeight (m : LinkKind) (D t : ℝ) : ℝ → ℂ :=
  match m with
  | .row => testWave₂ D t
  | .col => testWave D t

theorem output_cont (m : LinkKind) : Continuous (outputKernel m) := by
  cases m
  · exact second_cont
  · exact psi_cont

theorem output_decay (m : LinkKind) (x : ℝ) :
    |outputKernel m x| ≤ 8 * Real.exp (-|x|/4) := by
  cases m
  · exact second_decay x
  · exact psi_decay x

theorem uniform_transform {b : ℝ} (hb : 0 ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, |t| ≤ b → ∀ m, a ≤ ‖transform (outputKernel m) t‖ := by
  obtain ⟨a,ha,h⟩ := multipliers_lower hb
  refine ⟨a,ha,fun t ht m => ?_⟩
  cases m
  · exact (h t ht).2
  · exact (h t ht).1

theorem weight_cont (m : LinkKind) (D t : ℝ) : Continuous (fourierWeight m D t) := by
  cases m
  · exact testWave₂_cont D t
  · exact testWave_cont D t

theorem weight_vanish {D : ℝ} (hd : 1 ≤ D) (m : LinkKind) (t x : ℝ) (hx : D < |x|) :
    fourierWeight m D t x = 0 := by
  cases m
  · exact (testWave_support hd t hx).2.2
  · exact (testWave_support hd t hx).1

theorem weight_bound {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, 1 ≤ D → ∀ t, |t| ≤ b → ∀ m x, ‖fourierWeight m D t x‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := uniform_wave hb
  refine ⟨C,hc,fun D hd t ht m x => ?_⟩
  cases m
  · exact h D hd t ht x
  · exact (testWave_norm hd t x).trans hc

theorem weight_move {D : ℝ} (hd : 1 ≤ D) (m : LinkKind) (t z : ℝ) :
    (∫ x, fourierWeight m D t x * (testKernel m (x+z) : ℂ)) =
      ∫ x, testWave D t x * (outputKernel m (x+z) : ℂ) := by
  cases m
  · exact test_parts hd t z
  · rfl

theorem translate_transform (f : ℝ → ℝ) (t z : ℝ) :
    (∫ x, wave (-t) x * (f (x+z) : ℂ)) = wave t z * transform f t := by
  have he (x : ℝ) : wave (-t) x = wave t z * wave (-t) (x+z) := by
    rw [wave_sum,mul_left_comm,← wave_add,add_neg_cancel,wave_zero,mul_one]
  unfold transform
  conv_lhs => enter [2,x]; rw [he x,mul_assoc]
  rw [integral_const_mul,integral_add_right_eq_self (fun y => wave (-t) y * (f y : ℂ)) z]

end StrongAdditivity.IntegralProbe
