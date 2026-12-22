import StrongAdditivity.DecayRules

/-! # Polynomially controlled windows and a choice of mixing exponent -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open Filter Topology

open DecayScale
variable {s : DecayScale} {f g : ℕ → ℝ}

def width (s : DecayScale) (B n : ℕ) := (B:ℝ) * Real.log ((s.x n)⁻¹)

theorem exp_width (s : DecayScale) (B n : ℕ) :
    Real.exp (width s B n) = ((s.x n)⁻¹)^B := by
  rw [width,Real.exp_nat_mul,Real.exp_log (inv_pos.mpr (s.pos n))]

theorem width_pos (s : DecayScale) {B : ℕ} (hb : 0 < B) :
    ∀ᶠ n in atTop, 0 < width s B n := by
  filter_upwards [s.limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact mul_pos (by positivity) (Real.log_pos (one_lt_inv₀ (s.pos n) |>.mpr hn))

theorem width_moderate (s : DecayScale) (B : ℕ) : s.Moderate (width s B) := by
  apply ((Moderate.const s B).mul (Moderate.inv_scale s)).of_bound
  refine Eventually.of_forall fun n => ?_
  have he := inv_pos.mpr (s.pos n)
  have hh := Real.log_nonneg ((one_le_inv₀ (s.pos n)).mpr (s.small n))
  rw [width,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos he).trans
    (sub_le_self _ zero_le_one)) (by positivity)

theorem width_exp_moderate (s : DecayScale) (B : ℕ) :
    s.Moderate (fun n => Real.exp (width s B n)) := by
  simp only [exp_width]
  exact (Moderate.inv_scale s).pow B

theorem choose_step (h : s.Moderate g) (k : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ ∀ᶠ n in atTop, 2*s.x n^j ≤ 1/2 ∧ g n*s.x n^j ≤ 1 := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b+k+1,by omega,?_⟩
  filter_upwards [hb,s.limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hg hn
  have h₀ := (s.pos n).le
  constructor
  · have ht : s.x n^(b+k+1) ≤ s.x n^1 :=
      pow_le_pow_of_le_one h₀ (s.small n) (by omega)
    rw [pow_one] at ht
    linarith
  · apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hg)
      (pow_nonneg h₀ (b+k+1))).trans
    rw [inv_mul_le_iff₀ (pow_pos (s.pos n) _),mul_one]
    exact pow_le_pow_of_le_one h₀ (s.small n) (by omega)

theorem fast_arbitrary (h : s.Moderate g)
    (h' : ∀ k : ℕ, ∃ u : ℕ → ℝ, s.Fast u ∧
      ∀ᶠ n in atTop, |f n| ≤ g n*s.x n^k + u n) : s.Fast f := by
  obtain ⟨l,hl⟩ := h
  intro k
  obtain ⟨u,hu,he⟩ := h' (l+(k+1))
  filter_upwards [hl,he,hu (k+1),s.limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hg hf ht hn
  have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hg)
    (pow_nonneg (s.pos n).le (l+(k+1)))
  rw [pow_add,inv_mul_cancel_left₀ (pow_pos (s.pos n) l).ne'] at hm
  have ha := mul_le_mul_of_nonneg_left hn.le (pow_nonneg (s.pos n).le k)
  rw [pow_add,pow_succ] at hf
  rw [pow_succ] at hm ht
  linarith only [hm,ht,hf,ha,le_abs_self (u n)]

end StrongAdditivity.IntegralProbe
