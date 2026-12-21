import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # First and second derivative bounds on an interval -/

noncomputable section
namespace StrongAdditivity
open Set

theorem increment_nonneg {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, ∃ a, HasDerivAt f a t ∧ 0 ≤ a) : f 0 ≤ f b := by
  have hd : DifferentiableOn ℝ f (Icc 0 b) := by
    intro t ht
    obtain ⟨_,h₁,_⟩ := h t ht
    exact h₁.differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hd.continuousOn
    (hd.mono interior_subset) (by
      intro t ht
      obtain ⟨_,h₁,h₂⟩ := h t (interior_subset ht)
      rwa [h₁.deriv])
  exact hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb

theorem increment_lower {f : ℝ → ℝ} {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, ∃ a, HasDerivAt f a t ∧ c ≤ a) :
    c * b ≤ f b - f 0 := by
  have he : f 0 - c * 0 ≤ f b - c * b := by
    apply increment_nonneg (f := fun x => f x - c * x) hb
    intro t ht
    obtain ⟨a,ha,he⟩ := h t ht
    exact ⟨_,ha.sub ((hasDerivAt_id' t).const_mul c), by simpa using sub_nonneg.mpr he⟩
  linarith

theorem increment_bound {f : ℝ → ℝ} {b c e : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Icc 0 b, ∃ a, HasDerivAt f a t ∧ |a-c| ≤ e) :
    |f b - f 0 - b*c| ≤ b*e := by
  have hl := increment_lower (f := f) (c := c-e) hb (by
    intro t ht
    obtain ⟨a,ha,he⟩ := h t ht
    exact ⟨a,ha,by linarith [(abs_le.mp he).1]⟩)
  have hu := increment_lower (f := fun t => -f t) (c := -c-e) hb (by
    intro t ht
    obtain ⟨a,ha,he⟩ := h t ht
    exact ⟨-a,ha.neg,by linarith [(abs_le.mp he).2]⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem taylor_lower {f v : ℝ → ℝ} {b c : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc 0 b, ∃ a, HasDerivAt v a t ∧ c ≤ a) :
    b * v 0 + b^2 * c / 2 ≤ f b - f 0 := by
  let g := fun t : ℝ => f t - t * v 0 - t^2 * c / 2
  have h : g 0 ≤ g b := by
    apply increment_nonneg hb
    intro t ht
    have hl := increment_lower (f := v) (c := c) ht.1
      (fun s hs => hv s ⟨hs.1,hs.2.trans ht.2⟩)
    refine ⟨_, ((hf t ht).sub ((hasDerivAt_id' t).mul_const (v 0))).sub
      ((((hasDerivAt_id' t).pow 2).mul_const c).div_const 2), ?_⟩
    norm_num
    linarith
  unfold g at h
  linarith

theorem taylor_bounds {f v : ℝ → ℝ} {b c d : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc 0 b, ∃ a, HasDerivAt v a t ∧ c ≤ a ∧ a ≤ d) :
    b^2*c/2 ≤ f b - f 0 - b*v 0 ∧ f b - f 0 - b*v 0 ≤ b^2*d/2 := by
  have hl := taylor_lower hb hf (c := c) (by
    intro t ht
    obtain ⟨a,ha,he,_⟩ := hv t ht
    exact ⟨a,ha,he⟩)
  have hu := taylor_lower (f := fun x => -f x) (v := fun x => -v x) hb
    (fun t ht => (hf t ht).neg) (c := -d) (by
      intro t ht
      obtain ⟨a,ha,_,he⟩ := hv t ht
      exact ⟨-a,ha.neg,neg_le_neg he⟩)
  constructor <;> linarith

end StrongAdditivity
