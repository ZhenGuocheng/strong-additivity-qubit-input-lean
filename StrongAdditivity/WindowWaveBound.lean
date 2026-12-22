import StrongAdditivity.WindowWave

/-! # Uniform estimates for the translated test functions at bounded frequencies -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

variable {D t b : ℝ}

theorem supported_compact {f : ℝ → ℂ} (h : ∀ x, D < |x| → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -D) (b := D))
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h' => hx (h x h'))

theorem chi_norm (hd : 1 ≤ D) (x : ℝ) : ‖(chi D x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (chi_range hd x).1]
  exact (chi_range hd x).2

theorem testWave_norm (hd : 1 ≤ D) (t x : ℝ) : ‖testWave D t x‖ ≤ 1 := by
  rw [testWave,norm_mul,norm_wave,mul_one]
  exact chi_norm hd x

theorem uniform_wave (hb : 0 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, 1 ≤ D → ∀ t, |t| ≤ b → ∀ x, ‖testWave₂ D t x‖ ≤ C := by
  obtain ⟨K,hk,he⟩ := edge_bounds
  refine ⟨max 1 (2*K + 2*K*b + (2*K + 1*b)*b),le_max_left _ _,?_⟩
  intro D hd t ht x
  have ha : ‖angular t‖ ≤ b := by simpa [angular] using ht
  have h₁ : ‖(chi₁ D x : ℂ)‖ ≤ 2*K := by
    rw [Complex.norm_real,chi₁,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he _).1 (he _).1)
  have h₂ : ‖(chi₂ D x : ℂ)‖ ≤ 2*K := by
    rw [Complex.norm_real,chi₂,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he _).2 (he _).2)
  rw [testWave₂,norm_mul,norm_wave,mul_one]
  apply le_trans _ (le_max_right _ _)
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_add_le _ _).trans (add_le_add h₂
      ((norm_mul_le _ _).trans (mul_le_mul h₁ ha (norm_nonneg _) (by positivity))))
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((norm_add_le _ _).trans (add_le_add h₁
    ((norm_mul_le _ _).trans (mul_le_mul (chi_norm hd x) ha (norm_nonneg _) zero_le_one))))
    ha (norm_nonneg _) (by positivity)

end StrongAdditivity.IntegralProbe.Harmonic
