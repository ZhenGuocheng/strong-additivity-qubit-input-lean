import StrongAdditivity.WindowPowers
import StrongAdditivity.MixingAverage

/-! # Choice of the fixed mixing exponent for each target order -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open DecayScale Set
variable {s : DecayScale} {D K C P : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {q : ℕ → Parameter → ℝ}

theorem fast_average (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : s.Moderate D) (hK : s.Moderate K) (hC : s.Moderate C) (hP : s.Moderate P)
    (hf : ∀ n, Continuous (f n)) (hn : ∀ n t, 0 ≤ f n t)
    (hq : ∀ n, FiniteIntegral (q n)) (hp : ∀ n z, 0 ≤ q n z)
    (hs : s.Fast (fun n => iterated (q n)))
    (h : ∀ n, ∀ δ : ℝ, 0 < δ → 2*δ ≤ 1/2 → K n*δ ≤ 1 →
      ∀ c, |c| ≤ D n → ∀ r ∈ Ioc δ (2*δ),
        δ * f n c ≤ C n*δ^2 + P n * √(densitySquare (q n) (c,r))) :
    s.Fast (fun n => windowInt (D n) (f n)) := by
  have h₁ := (((Moderate.const s 8).mul (hD.pow 2)).mul (hC.pow 2)).sqrt
  have h₂ := (((Moderate.const s 4).mul hD).mul (hP.pow 2)).sqrt
  apply fast_arbitrary h₁
  intro k
  obtain ⟨j,hj,hstep⟩ := choose_step hK k
  have hu : s.Moderate (fun n => (s.x n^j)⁻¹) := by
    simp only [← inv_pow]
    exact (Moderate.inv_scale s).pow j
  refine ⟨_,(h₂.mul (hu.pow 3).sqrt).mul_fast hs.sqrt,?_⟩
  filter_upwards [hd,hstep] with n hd' ht
  have h₀ : 0 ≤ windowInt (D n) (f n) := integral_nonneg (hn n)
  rw [abs_of_nonneg h₀]
  have hh := window_average hd' (pow_pos (s.pos n) j) ht.1 (hf n) (hn n)
    (hq n) (hp n) (h n _ (pow_pos (s.pos n) j) ht.1 ht.2)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (s.pos n).le (s.small n) hj) (Real.sqrt_nonneg _)) le_rfl)

end StrongAdditivity.IntegralProbe
