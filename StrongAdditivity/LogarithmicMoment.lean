import StrongAdditivity.PaperFactors
import StrongAdditivity.FourierDecay
import StrongAdditivity.SignAverage

/-! # First moment of the probe density and the integrated relative-logarithm bound -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open MeasureTheory Filter Topology Set RelativeLog

theorem laplace_first :
    Integrable (fun c : ℝ => laplace c * |c|) ∧ (∫ c : ℝ, laplace c * |c|) ≤ 8 := by
  have h (c : ℝ) : laplace c * |c| ≤ 2 * Real.exp (-|c|/2) := by
    calc
      _ ≤ laplace c * (2 * Real.exp (|c|/2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (|c|/2)]
      _ = _ := by
        rw [laplace,mul_left_comm,← Real.exp_add]
        congr 2
        ring
  obtain ⟨hi,he⟩ := Harmonic.exp_mass (by norm_num : (0:ℝ) < 2)
  have hi' := hi.const_mul 2
  have hc : Continuous (fun c : ℝ => laplace c * |c|) := by unfold laplace; fun_prop
  have hh := hi'.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun c =>
    (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_le (h c)))
  refine ⟨hh,(integral_mono hh hi' h).trans ?_⟩
  rw [integral_const_mul,he]
  norm_num

theorem probe_first :
    Integrable (fun z : ℝ × ℝ => probeDensity z * |z.1|) parameterMeasure ∧
    (∫ z, probeDensity z * |z.1| ∂parameterMeasure) ≤ 4 := by
  have hi : Integrable (fun z : ℝ × ℝ => probeDensity z * |z.1|) parameterMeasure :=
    laplace_first.1.comp_fst (volume.restrict (Ioc (0:ℝ) (1/2)))
  refine ⟨hi,?_⟩
  unfold parameterMeasure at *
  rw [integral_prod _ hi]
  have he (c : ℝ) : (∫ r in Ioc (0:ℝ) (1/2), probeDensity (c,r) * |(c,r).1|) =
      (laplace c * |c|) / 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    change (∫ _ : ℝ in (0:ℝ)..(1/2), laplace c * |c|) = _
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  simp only [he,integral_div]
  linarith [laplace_first.2]

theorem probe_complexity (M l : ℝ) :
    Integrable (fun z : ℝ × ℝ => probeDensity z * complexity M l z.1) parameterMeasure ∧
    (∫ z, probeDensity z * complexity M l z.1 ∂parameterMeasure) ≤ complexity M l 0 + 4 := by
  simp only [complexity,abs_zero,add_zero]
  have h₁ := probe_integrable.mul_const (1+Real.log M+|Real.log l|)
  have h₂ := probe_first.1
  have eq : (fun z : ℝ × ℝ => probeDensity z * (1 + Real.log M + |Real.log l| + |z.1|)) =
      fun z => probeDensity z * (1+Real.log M+|Real.log l|) + probeDensity z * |z.1| := by
    ext z; rw [mul_add]
  rw [eq]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_mul_const,probe_mass,one_mul]
  exact add_le_add le_rfl probe_first.2

variable {I : Type} [Fintype I] [DecidableEq I] {u : Regulation I} (o : Ordering u)

/-- The measure has one flagged component, both orders per link, and a single
copy of the original (unscaled) probe for each chosen orientation. -/
def integratedSize (M p : ℝ) :=
  let l := cutoff p
  complexity M l 0 +
    u.ε * (2 * Fintype.card I * ((∫ t in Ioc l 1, density t) * complexity M l 0) +
      ((o.rows.card : ℝ) + o.cols.card) *
        (∫ z, probeDensity z * complexity M l z.1 ∂parameterMeasure))

def sizeConstant := (1:ℝ) + u.ε * (128 * Fintype.card I +
  5 * ((o.rows.card : ℝ) + o.cols.card))

omit [DecidableEq I] in
theorem integrated_size {M p : ℝ} (hm : 1 ≤ M) (hp : 0 < p) (hp' : p ≤ 1) :
    cutoff p * integratedSize o M p ≤ sizeConstant o * complexity M (cutoff p) 0 * p^126 := by
  let D := complexity M (cutoff p) 0
  have hd : 1 ≤ D := by
    unfold D complexity
    linarith [Real.log_nonneg hm,abs_nonneg (Real.log (cutoff p)),abs_nonneg (0:ℝ)]
  have h₀ : 0 ≤ D := zero_le_one.trans hd
  have hx : 1 ≤ (p^2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hp.le hp')
  have h₁ := le_mul_of_one_le_left h₀ hx
  have h₂ := (probe_complexity M (cutoff p)).2.trans (by linarith : D + 4 ≤ 5*((p^2)⁻¹*D))
  unfold integratedSize
  dsimp only
  rw [density_mass hp hp']
  have h₃ : 64 * ((p^2)⁻¹ - 1) * D ≤ 64 * (p^2)⁻¹ * D :=
    mul_le_mul_of_nonneg_right (by linarith) h₀
  have h₄ := add_le_add h₁ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2 * (Fintype.card I : ℝ)))
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (o.rows.card : ℝ) + o.cols.card)))
    u.pos.le)
  apply (mul_le_mul_of_nonneg_left h₄ (cutoff_pos hp).le).trans_eq
  unfold sizeConstant D cutoff
  field_simp
  ring

omit [DecidableEq I] in
theorem station_size {M p : ℝ} (hm : 1 ≤ M) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : |Real.log (cutoff p)| ≤ M) :
    cutoff p * integratedSize o M p ≤ sizeConstant o * (2*M) * cutoff p ^ (1 - 1/64 : ℝ) := by
  have he : complexity M (cutoff p) 0 ≤ 2*M := by
    rw [complexity,abs_zero]
    linarith only [hl,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
  have hs : 0 ≤ sizeConstant o := by
    have hu := u.pos
    unfold sizeConstant
    positivity
  apply (integrated_size o hm hp hp').trans
  have hpow : cutoff p ^ (1 - 1/64 : ℝ) = p^126 := by
    rw [cutoff,← Real.rpow_natCast_mul hp.le,
      show (128:ℕ) * (1 - 1/64 : ℝ) = ((126:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs) (by positivity)

end StrongAdditivity.IntegralProbe
