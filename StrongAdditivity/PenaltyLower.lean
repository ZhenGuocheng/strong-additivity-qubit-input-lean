import StrongAdditivity.PenaltyScore

/-! # From the full ordered penalty to one link on a fixed subinterval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {p : ℝ} {S : Segment → GainMap I} {T : Trial I A}

theorem ordered_test (hs : Joint S) (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 ≤ T.R) :
    IntegrableOn (fun t => density t * T.test (S (clip t))) (Ioc (cutoff p) 1) :=
  (test_integrable hs (density_integrable hp hp') continuous_clip T hr).1

omit [Fintype I] in
theorem ordered_nonneg (hp : 0 < p) {f : GainMap I → ℝ} (hn : ∀ s, 0 ≤ f (S s)) :
    0 ≤ ordered p S f :=
  setIntegral_nonneg measurableSet_Ioc (fun _ ht =>
    mul_nonneg (density_pos ((cutoff_pos hp).trans ht.1)).le (hn _))

theorem ordered_lower (hs : Joint S) (hp : 0 < p) (hp' : p ≤ 1) (hl : cutoff p ≤ 1/2)
    (hr : 0 ≤ T.R) (hn : ∀ s, 0 ≤ T.test (S s)) {q b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ s : Segment, 1/2 ≤ s.val → q ≤ b * T.test (S s)) :
    q/2 ≤ b * ordered p S T.test := by
  have hu : (1:ℝ)/2 ≤ 1 := by norm_num
  have hi := ordered_test hs hp hp' hr
  have hsub : Ioc (1/2 : ℝ) 1 ⊆ Ioc (cutoff p) 1 := Ioc_subset_Ioc_left hl
  have he : (∫ _ : ℝ in Ioc (1/2 : ℝ) 1, q) = q/2 := by
    rw [← intervalIntegral.integral_of_le hu,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [← he]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi ?_ hsub.eventuallyLE) hb)
  · rw [← integral_const_mul]
    apply setIntegral_mono_on (integrableOn_const (by simp)) ((hi.mono_set hsub).const_mul b)
      measurableSet_Ioc
    intro t ht
    have ht' : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans ht.1
    have hy := hf (clip t) (by rw [clip_val ⟨ht'.le,ht.2⟩]; exact ht.1.le)
    exact hy.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (hn _) (density_one ht' ht.2)) hb)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (density_pos ((cutoff_pos hp).trans ht.1)).le (hn _)

omit [Fintype I] in
theorem ordered_mass (hp : 0 < p) (hp' : p ≤ 1) (S : Segment → GainMap I) :
    mass (ordered p S) = 64 * ((p^2)⁻¹-1) := by
  simp only [mass,ordered,integrate,mul_one,density_mass hp hp']

end StrongAdditivity.IntegralProbe
