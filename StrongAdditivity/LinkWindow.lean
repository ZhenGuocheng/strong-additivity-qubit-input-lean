import StrongAdditivity.LinkTotal

/-! # Retaining the half-to-one interval in a single link -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
theorem mix_step {W : CMatrix A} (hx : 0 ≤ X) (he : 0 ≤ E) (hw : X ≤ W)
    (hr : 0 < r) (hr' : r ≤ 1) :
    0 ≤ density r * gainBoth W E r - density r * gainBoth X E r ∧
    mixGain W (r • E) - mixGain X (r • E) ≤
      density r * gainBoth W E r - density r * gainBoth X E r := by
  have ha := mixGain_mono hx hw (smul_nonneg hr.le he)
  have hb := mixGain_mono (smul_nonneg hr.le hx) (smul_le_smul_of_nonneg_left hw hr.le) he
  rw [mixGain_comm _ E,mixGain_comm _ E] at hb
  rw [← mul_sub]
  have hh : mixGain W (r • E) - mixGain X (r • E) ≤
      density r * (gainBoth W E r - gainBoth X E r) := by
    apply le_trans _ (le_mul_of_one_le_left
      (show 0 ≤ gainBoth W E r - gainBoth X E r from sub_nonneg.mpr (add_le_add ha hb))
      (density_one hr hr'))
    unfold gainBoth
    linarith
  exact ⟨(sub_nonneg.mpr ha).trans hh,hh⟩

theorem link_window (hx : 0 ≤ X) (he : 0 ≤ E) (ht : 0 ≤ T) :
    (1/2:ℝ) * ((g (X+(1/2:ℝ) • E+T)-g (X+(1/2:ℝ) • E)) - (g (X+T)-g X)) ≤
      link (X+T) E - link X E := by
  let b := (g (X+(1/2:ℝ) • E+T)-g (X+(1/2:ℝ) • E)) - (g (X+T)-g X)
  let f (r : ℝ) := density r * gainBoth (X+T) E r - density r * gainBoth X E r
  have hw : X ≤ X+T := le_add_of_nonneg_right ht
  have hi : IntegrableOn f (Ioc 0 1) :=
    (both_integrable (add_nonneg hx ht) he).sub (both_integrable hx he)
  have hp : Ioc (1/2:ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by norm_num)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact (mix_step hx he hw h.1 h.2).1
  have hm : (∫ _ in Ioc (1/2:ℝ) 1, b) ≤ ∫ r in Ioc 0 1, f r := by
    apply le_trans _ (setIntegral_mono_set hi hn hp.eventuallyLE)
    apply setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hp) measurableSet_Ioc
    intro t ht'
    apply le_trans _ (mix_step hx he hw (hp ht').1 ht'.2).2
    have hg := g_increment (add_nonneg hx (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) he))
      (add_le_add le_rfl (smul_le_smul_of_nonneg_right ht'.1.le he)) ht
    unfold mixGain b
    rw [add_right_comm X T]
    linarith
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),
    intervalIntegral.integral_const,smul_eq_mul,show (1:ℝ)-1/2=1/2 by norm_num] at hm
  rw [link,link,← integral_sub (both_integrable (add_nonneg hx ht) he) (both_integrable hx he)]
  exact hm

end StrongAdditivity.IntegralProbe
