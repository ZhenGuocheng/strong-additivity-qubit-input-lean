import StrongAdditivity.LogPairing
import StrongAdditivity.ResolventGap
import StrongAdditivity.ParallelSum

/-! # A local lower bound extracted from a logarithm difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem Averages.lower_on {f : ℝ → ℝ} {x a b c : ℝ} (h : Averages f x)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, c ≤ f t) : (b-a)*c ≤ x := by
  have hi := (h.cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hab
  have hm := intervalIntegral.integral_mono_on (f := fun _ => c) hab
    intervalIntegrable_const hi hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  rw [← h.value]
  refine hm.trans (intervalIntegral.integral_mono_interval ha hab hb ?_ h.integrable)
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hn t ⟨ht.1.le,ht.2⟩

variable {A : Type} [Fintype A] [DecidableEq A] {X T : CMatrix A}

theorem green_change (hx : 0 ≤ X) {s z : ℝ} (hs : 0 < s) (hz : 0 < z)
    (he : 1 - s = s * z) : logRes X s = s⁻¹ • green X z := by
  rw [logRes, logBlend, he, add_comm, mul_smul, ← smul_add, pd_inv_smul (shifted_pd hx hz) hs]
  rfl

theorem resDiff_green (hx : X.PosDef) (ht : 0 ≤ T) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : 0 < s) (hz : 0 < z) (he : 1 - s = s * z) :
    resDiff X (X + T) s = (s⁻¹)^2 • greenGap X T z := by
  have h := (logRes_gap hx (hx.add_posSemidef (nonneg_iff_posSemidef.mp ht)) hs).symm
  rw [green_change hx.posSemidef.nonneg hs' hz he,
    green_change (add_nonneg hx.posSemidef.nonneg ht) hs' hz he, ← smul_sub] at h
  rw [← inv_smul_smul₀ hs'.ne' (resDiff X (X + T) s), h, smul_smul, ← sq]
  rfl

theorem local_green_bound (hx : X.PosDef) (ht : 0 ≤ T)
    {M : CMatrix A} (hm : 0 ≤ M) {l c : ℝ} (hl : 0 < l) (hc : 0 ≤ c)
    (hb : ∀ z ∈ Icc l (2*l), c ≤ trPair M (greenGap X T z)) :
    l*c/2 ≤ trPair M (cfc Real.log (X + T) - cfc Real.log X) := by
  have hy := hx.add_posSemidef (nonneg_iff_posSemidef.mp ht)
  have h := avg_log_diff hy hx M
  let a := (1 + 2*l)⁻¹
  let b := (1 + l)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hab : a ≤ b := inv_anti₀ (by positivity : 0 < 1+l) (by linarith : 1+l ≤ 1+2*l)
  have hf : ∀ s ∈ Icc a b, (1+l)^2*c ≤ trPair M (resDiff X (X+T) s) := by
    intro s hs
    have hs' := ha.trans_le hs.1
    let z := s⁻¹ - 1
    have h₁ : 1+l ≤ s⁻¹ := by
      simpa only [b, inv_inv] using (inv_anti₀ hs' hs.2)
    have h₂ : s⁻¹ ≤ 1+2*l := by
      simpa only [a, inv_inv] using (inv_anti₀ ha hs.1)
    have hz : z ∈ Icc l (2*l) := by unfold z; constructor <;> linarith
    rw [resDiff_green hx ht ⟨hs'.le, hs.2.trans hb'⟩ hs' (hl.trans_le hz.1)
      (by unfold z; field_simp), trPair_smul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) (hb z hz) hc (sq_nonneg _)
  have hn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ trPair M (resDiff X (X+T) s) :=
    fun _ hs => trPair_nonneg hm (resDiff_nonneg hx hy (le_add_of_nonneg_right ht) hs)
  refine le_trans ?_ (h.lower_on hn ha.le hb' hab hf)
  unfold a b
  field_simp
  nlinarith

end StrongAdditivity
