import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Polynomial growth and decay faster than every power of the comparison scale -/

noncomputable section
namespace StrongAdditivity
open Filter Topology

structure DecayScale where
  x : ℕ → ℝ
  pos : ∀ n, 0 < x n
  small : ∀ n, x n ≤ 1
  limit : Tendsto x atTop (𝓝 0)

namespace DecayScale

def Fast (s : DecayScale) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, |f n| ≤ s.x n ^ k

def Moderate (s : DecayScale) (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, |f n| ≤ (s.x n ^ k)⁻¹

variable {s : DecayScale} {f g : ℕ → ℝ}

theorem Fast.zero (s : DecayScale) : s.Fast (fun _ => 0) := by
  intro k
  exact Eventually.of_forall fun n => (abs_zero.trans_le (pow_nonneg (s.pos n).le k))

theorem Fast.mono (h : s.Fast f) (he : ∀ᶠ n in atTop, |g n| ≤ |f n|) : s.Fast g := by
  intro k
  filter_upwards [h k,he] with n hn hn'
  exact hn'.trans hn

theorem Fast.of_bound (h : s.Fast f) (he : ∀ᶠ n in atTop, |g n| ≤ f n) : s.Fast g :=
  h.mono (he.mono fun _ hn => hn.trans (le_abs_self _))

theorem Fast.neg (h : s.Fast f) : s.Fast (fun n => -f n) :=
  h.mono (Eventually.of_forall fun _ => (abs_neg _).le)

theorem Fast.tendsto (h : s.Fast f) : Tendsto f atTop (𝓝 0) := by
  have he := h 1
  simp only [pow_one] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using s.limit.neg)
    s.limit (he.mono fun _ hn => (abs_le.mp hn).1) (he.mono fun _ hn => (abs_le.mp hn).2)

theorem Fast.add (h : s.Fast f) (h' : s.Fast g) : s.Fast (fun n => f n + g n) := by
  intro k
  filter_upwards [h (k+1), h' (k+1), s.limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hf hg hs
  apply (abs_add_le _ _).trans
  rw [pow_succ] at hf hg
  have he := mul_le_mul_of_nonneg_left (le_of_lt hs) (pow_nonneg (s.pos n).le k)
  linarith

theorem Fast.sub (h : s.Fast f) (h' : s.Fast g) : s.Fast (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Fast.sqrt (h : s.Fast f) : s.Fast (fun n => √(f n)) := by
  intro k
  filter_upwards [h (k*2)] with n hf
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff,← pow_mul]
  exact ⟨pow_nonneg (s.pos n).le _,(le_abs_self _).trans hf⟩

theorem Moderate.const (s : DecayScale) (c : ℝ) : s.Moderate (fun _ => c) := by
  refine ⟨1,?_⟩
  have h := s.limit.const_mul |c|
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [pow_one,← one_div,le_div_iff₀ (s.pos n)]
  exact le_of_lt hn

theorem Moderate.mono (h : s.Moderate f) (he : ∀ᶠ n in atTop, |g n| ≤ |f n|) :
    s.Moderate g := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [hk,he] with n hn hn'
  exact hn'.trans hn

theorem Moderate.of_bound (h : s.Moderate f) (he : ∀ᶠ n in atTop, |g n| ≤ f n) :
    s.Moderate g := h.mono (he.mono fun _ hn => hn.trans (le_abs_self _))

theorem Moderate.mul (h : s.Moderate f) (h' : s.Moderate g) :
    s.Moderate (fun n => f n * g n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with n hf hg
  rw [pow_add,mul_inv,abs_mul]
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

theorem Fast.mul_mod (h : s.Fast f) (h' : s.Moderate g) : s.Fast (fun n => f n * g n) := by
  obtain ⟨k,hk⟩ := h'
  intro l
  filter_upwards [h (l+k), hk] with n hf hg
  rw [abs_mul]
  apply (mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)).trans_eq
  rw [pow_add, mul_inv_cancel_right₀ (pow_pos (s.pos n) k).ne']

theorem Moderate.mul_fast (h : s.Moderate f) (h' : s.Fast g) : s.Fast (fun n => f n * g n) := by
  simpa only [mul_comm] using h'.mul_mod h

end DecayScale
end StrongAdditivity
