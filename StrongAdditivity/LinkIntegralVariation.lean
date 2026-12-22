import StrongAdditivity.PenaltyGradient
import StrongAdditivity.PairIntegral

/-! # Passing the resolvent lower variation through the ordered link integrals -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {r c δ : ℝ}

theorem trPair_estimate (T R : CMatrix A) :
    -(‖pairing (1 : CMatrix A)‖ * (‖T‖*‖R‖)) ≤ trPair T R := by
  have he : pairing (1 : CMatrix A) (T*R) = trPair T R := by
    change trPair (T*R) 1 = _
    rw [trPair,Matrix.mul_one,trPair]
  rw [← he]
  refine neg_le.mp ((neg_le_abs _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact ((pairing (1 : CMatrix A)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le T R) (norm_nonneg _))

theorem uniform_curve (hδ : 0 < δ) (he : 0 ≤ E)
    (hz : Z.IsHermitian) (hq : Q.IsHermitian)
    (h : ∀ s, δ • (1 : CMatrix A) ≤ parabola X Z Q s) :
    ∃ B : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1,
      LowerCurve (fun y => gainBoth (parabola X Z Q (s+y)) E t) (-B * √t) := by
  have hd (s) := pd_of_lower hδ (h s)
  obtain ⟨b,hb⟩ := curvature_bound hd
  refine ⟨‖pairing (1 : CMatrix A)‖ * ((2*(‖E‖/δ)+2)*b),?_⟩
  intro t ht s hs
  have ha := step_norm (hd s) he ht (by positivity) (relative_floor hδ (h s) he)
  have hk : (Z + (2*s) • Q).IsHermitian := hz.add (hq.smul (show IsSelfAdjoint (2*s) from star_trivial _))
  simp_rw [parabola_shift X Z Q s]
  apply (linkStep_variation (hd s) he ht.1 hk (Q := Q) fun y => by
    rw [← parabola_shift]; exact hd _).weaken
  apply le_trans _ (trPair_estimate _ (curvature X Z Q s))
  rw [neg_mul,neg_le_neg_iff,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_right_comm _ b]
  exact mul_le_mul ha (hb s hs) (norm_nonneg _) (by positivity)

theorem symmetric_lower {f : ℝ → ℝ} {a s : ℝ} (hc : Continuous f) (hs : s ≠ 0)
    (hs' : |s| ≤ 1) (hl : ∀ x ∈ Icc (-1:ℝ) 1, LowerCurve (fun y => f (x+y)) a) :
    a ≤ symmetric f s := by
  have hu := lower_on_interval (a := a) (abs_nonneg s) hc.continuousOn
    (fun x hx => hl x ⟨(neg_le_neg hs').trans hx.1.le,hx.2.le.trans hs'⟩)
  rw [symmetric,le_div_iff₀' (sq_pos_of_ne_zero hs)]
  rcases le_total 0 s with hp|hn
  · rw [abs_of_nonneg hp] at hu
    linarith
  rw [abs_of_nonpos hn,neg_neg,neg_sq] at hu
  linarith

theorem link_variation (hδ : 0 < δ) (he : 0 ≤ E) (hz : Z.IsHermitian) (hq : Q.IsHermitian)
    (h : ∀ s, δ • (1 : CMatrix A) ≤ parabola X Z Q s) :
    LowerCurve (fun s => link (parabola X Z Q s) E)
      (trPair (gradient X E) (Q - Z * X⁻¹ * Z)) := by
  have hd (s) := pd_of_lower hδ (h s)
  have hx : X.PosDef := by simpa only [parabola_zero] using hd 0
  obtain ⟨B,hB⟩ := uniform_curve hδ he hz hq h
  obtain ⟨hi,heq⟩ := gradient_pair hx he (Q - Z * X⁻¹ * Z)
  rw [heq]
  apply lower_integral (F := fun r s => density r * gainBoth (parabola X Z Q s) E r)
    (fun s => both_integrable (hd s).posSemidef.nonneg he) hi
    ((root_integrable zero_le_one).const_mul (-B))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (linkStep_variation hx he ht.1 hz hd).mul_const (density_pos ht.1).le
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show |(0:ℝ)| < 1 by simp) |>
    (continuous_abs.tendsto 0).eventually |>.filter_mono nhdsWithin_le_nhds)] with s hs hs'
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh := symmetric_lower ((continuous_const (y := density t)).mul
    (both_cont (fun s => (hd s).posSemidef.nonneg) he ht.1)) hs (le_of_lt hs')
    (fun x hx => (hB t ht x hx).mul_const (density_pos ht.1).le)
  rw [mul_left_comm]
  exact hh

end StrongAdditivity.IntegralProbe
