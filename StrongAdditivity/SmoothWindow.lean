import StrongAdditivity.SmoothEdges
import StrongAdditivity.KernelRegularity

/-! # Fixed-width smooth transitions translated to the two ends of the window -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

def chi (D x : ℝ) := smoothTransition (x+D) - smoothTransition (x+(1-D))
def chi₁ (D x : ℝ) := edge₁ (x+D) - edge₁ (x+(1-D))
def chi₂ (D x : ℝ) := edge₂ (x+D) - edge₂ (x+(1-D))

theorem chi_smooth (D : ℝ) {n : ℕ∞} : ContDiff ℝ n (chi D) :=
  (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem chi_deriv (D x : ℝ) : HasDerivAt (chi D) (chi₁ D x) x := by
  have he (z : ℝ) : HasDerivAt (fun y => smoothTransition (y+z)) (edge₁ (x+z)) x := by
    simpa only [Function.comp_def,mul_one] using
      (edge_has (x+z)).comp x ((hasDerivAt_id' x).add_const z)
  exact (he D).sub (he (1-D))

theorem chi_second (D x : ℝ) : HasDerivAt (chi₁ D) (chi₂ D x) x := by
  have he (z : ℝ) : HasDerivAt (fun y => edge₁ (y+z)) (edge₂ (x+z)) x := by
    simpa only [Function.comp_def,mul_one] using
      (edge_second (x+z)).comp x ((hasDerivAt_id' x).add_const z)
  exact (he D).sub (he (1-D))

theorem chi_cont (D : ℝ) : Continuous (chi D) :=
  (chi_smooth D (n := 1)).continuous

theorem chi₁_cont (D : ℝ) : Continuous (chi₁ D) :=
  continuous_iff_continuousAt.mpr fun x => (chi_second D x).continuousAt

theorem chi₂_cont (D : ℝ) : Continuous (chi₂ D) :=
  (edge₂_cont.comp (continuous_id.add continuous_const)).sub
    (edge₂_cont.comp (continuous_id.add continuous_const))

variable {D x : ℝ}

theorem chi_range (hd : 1 ≤ D) (x : ℝ) : chi D x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (smoothTransition.monotone (by linarith)),
    (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)⟩

theorem chi_inside (hx : |x| ≤ D-1) : chi D x = 1 := by
  rw [chi,smoothTransition.one_of_one_le (by linarith [(abs_le.mp hx).1]),
    smoothTransition.zero_of_nonpos (by linarith [(abs_le.mp hx).2]),sub_zero]

theorem chi_outside (hd : 1 ≤ D) (hx : D < |x|) :
    chi D x = 0 ∧ chi₁ D x = 0 ∧ chi₂ D x = 0 := by
  rcases lt_abs.mp hx with h|h
  · have ha : 1 < x+D := by linarith
    have hb : 1 < x+(1-D) := by linarith
    obtain ⟨h₁,h₂⟩ := edge_eq (x := x+D) (fun h => ha.not_ge h.2)
    obtain ⟨h₃,h₄⟩ := edge_eq (x := x+(1-D)) (fun h => hb.not_ge h.2)
    simp [chi,chi₁,chi₂,h₁,h₂,h₃,h₄,smoothTransition.one_of_one_le ha.le,
      smoothTransition.one_of_one_le hb.le]
  · have ha : x+D < 0 := by linarith
    have hb : x+(1-D) < 0 := by linarith
    obtain ⟨h₁,h₂⟩ := edge_eq (x := x+D) (fun h => ha.not_ge h.1)
    obtain ⟨h₃,h₄⟩ := edge_eq (x := x+(1-D)) (fun h => hb.not_ge h.1)
    simp [chi,chi₁,chi₂,h₁,h₂,h₃,h₄,smoothTransition.zero_of_nonpos ha.le,
      smoothTransition.zero_of_nonpos hb.le]

end StrongAdditivity.IntegralProbe.Harmonic
