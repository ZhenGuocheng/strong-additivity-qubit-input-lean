import StrongAdditivity.WeightedShift
import StrongAdditivity.CutoffCommutator

/-! # Absolute integrability and the exact uncut operator Fourier transform -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Frequency Regulation.Samples Set
open scoped Matrix.Norms.Frobenius HSIntegration
variable {A : Type} [Fintype A] [DecidableEq A] {x y V T S : CMatrix A}
    {m : LinkKind} {D t b : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
variable {p : ℝ}

theorem measurable_normed {F : Type} [NormedAddCommGroup F] {g : ℝ → F} (h : Continuous g) :
    AEStronglyMeasurable g volume := h.aestronglyMeasurable

theorem integrable_wave_shift (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x) (t : ℝ) :
    Integrable (fun c => wave (-t) c •
      spectralShift x y (linkV m x y) (outputKernel m) c) := by
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ Z, HS Z ≤ B * HS (Z*leftRoot y) := ⟨_,unweight hy⟩
  have hi := ((exp_mass (by norm_num : (0:ℝ) < 4)).1.const_mul (shiftCost p x y)).const_mul |B|
  refine hi.mono' (measurable_normed (F := CMatrix A)
    ((wave_cont (-t)).smul (shift_cont (output_cont m) x y (linkV m x y)))) ?_
  filter_upwards with c
  rw [norm_smul,norm_wave,one_mul]
  apply (hB _).trans
  exact mul_le_mul (le_abs_self B) (weighted_shift hx hy hp hg hh c)
    (HS_nonneg _) (abs_nonneg _)

theorem uncut_identity (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x) (t : ℝ) :
    spectralIntegral x y (linkV m x y) (outputKernel m) (wave (-t)) =
      transform (outputKernel m) t • linkFlow x y (linkV m x y) t :=
  spectral_full (integrable_wave_shift hx hy hp hg hh t)

theorem subtract_cutoff (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x)
    (hd : 1 ≤ D) (t : ℝ) :
    let V := linkV m x y
    let f := outputKernel m
    transform f t • linkFlow x y V t - cutoffFlow m x y D t =
      spectralIntegral x y V f (fun c => wave (-t) c - testWave D t c) ∧
    Integrable (fun c => (wave (-t) c - testWave D t c) • spectralShift x y V f c) := by
  have hi := integrable_wave_shift hx hy hp hg hh t
  have hj := spectral_support (output_cont m) (testWave_cont D t)
    (supported_compact (D := D) (fun _ h => (testWave_support hd t h).1)) x y (linkV m x y)
  dsimp only
  rw [← uncut_identity hx hy hp hg hh t,cutoffFlow]
  simp only [spectralIntegral,sub_smul]
  exact ⟨(integral_sub hi hj).symm,hi.sub hj⟩

end StrongAdditivity.IntegralProbe
