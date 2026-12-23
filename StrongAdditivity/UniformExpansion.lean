import StrongAdditivity.IntervalLimits
import StrongAdditivity.FourthGain

/-! # Exchanging the exact second coefficient with both averages -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D : I → CMatrix A} {R L : ℝ}

structure UniformExpansion (P : GainMap I → Prop) (Y D : I → CMatrix A) (R L : ℝ) : Prop where
  estimate : ∀ k : ℝ, 0 < k → ∀ t, |t| ≤ R → ∀ S, P S →
    |S.flux Y D k t - S.profile Y D t| ≤ k^2 * L

namespace UniformExpansion

def step (n : ℕ) := 1 / ((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem error_tends (L : ℝ) : Tendsto (fun n => step n ^ 2 * L) atTop (𝓝 0) := by
  have hh : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using (hh.pow 2).mul_const L

variable (h : UniformExpansion P Y D R L)
include h

theorem profile_test {t : ℝ} (ht : |t| ≤ R) : Test P (fun S => S.profile Y D t) :=
  Test.limit (fun n => Test.flux Y D (step n) P t) (error_tends L)
    fun n => h.estimate _ (step_pos n) t ht

theorem area_test (hr : 0 ≤ R) :
    Test P (fun S => ∫ t in (-R)..R, S.profile Y D t) := by
  apply Test.limit (fun n => Test.area Y D (step n) R P)
    (show Tendsto (fun n => step n ^ 2 * L * (2*R)) atTop (𝓝 0) by
      simpa only [zero_mul] using (error_tends L).mul_const (2*R))
  intro n S hs
  exact GainMap.area_comparison hr fun t ht => h.estimate _ (step_pos n) t ht S hs

theorem averaged_error (hf : Functional P F) {k t : ℝ} (hk : 0 < k) (ht : |t| ≤ R) :
    |F (fun S => S.flux Y D k t) - F (fun S => S.profile Y D t)| ≤ k^2 * L * mass F :=
  hf.compare (Test.flux _ _ _ _ _) (h.profile_test ht) (h.estimate k hk t ht)

theorem integrate_profile (hf : Functional P F) (he : Exact F) (hr : 0 ≤ R) :
    IntervalIntegrable (fun t => F (fun S => S.profile Y D t)) volume (-R) R ∧
    F (fun S => ∫ t in (-R)..R, S.profile Y D t) =
      ∫ t in (-R)..R, F (fun S => S.profile Y D t) := by
  have hi (n : ℕ) := average_area Y D (step n) R hf he hr
  have ht : Tendsto (fun n => step n ^ 2 * L * mass F) atTop (𝓝 0) := by
    simpa only [zero_mul] using (error_tends L).mul_const (mass F)
  obtain ⟨hu,hv⟩ := interval_limit (g := fun t => F (fun S => S.profile Y D t)) hr
    (fun n => (hi n).1) ht (fun n _ hw => h.averaged_error hf (step_pos n) hw)
  refine ⟨hu,tendsto_nhds_unique ?_ hv⟩
  have hl : Tendsto (fun n => step n ^ 2 * L * (2*R) * mass F) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((error_tends L).mul_const (2*R)).mul_const (mass F)
  apply tends_by_bound hl
  intro n
  rw [← (hi n).2]
  apply hf.compare (Test.area _ _ _ _ _) (h.area_test hr)
  intro S hs
  exact GainMap.area_comparison hr fun t ht => h.estimate _ (step_pos n) t ht S hs

end UniformExpansion

end StrongAdditivity.IntegralProbe
