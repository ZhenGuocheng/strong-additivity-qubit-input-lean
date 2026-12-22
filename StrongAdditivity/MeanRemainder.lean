import StrongAdditivity.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # An exponential inequality for the two eigenvalue comparison -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

theorem increasing_between {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (d : ∀ t ∈ Icc a b, ∃ u, HasDerivAt f u t ∧ 0 ≤ u) : f a ≤ f b := by
  have hd : DifferentiableOn ℝ f (Icc a b) := by
    intro t ht
    obtain ⟨_,hu,_⟩ := d t ht
    exact hu.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hd.continuousOn
    (hd.mono interior_subset) ?_ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  intro t ht
  obtain ⟨_,hu,hv⟩ := d t (interior_subset ht)
  rwa [hu.deriv]

theorem minimum_zero {f g k : ℝ → ℝ}
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (k t) t)
    (hf : f 0 = 0) (hg : g 0 = 0) (hk : ∀ t, 0 ≤ k t) (t : ℝ) : 0 ≤ f t := by
  have hm := monotone_of_hasDerivAt_nonneg dg hk
  rcases le_total 0 t with h|h
  · rw [← hf]
    exact increasing_between h fun s hs => ⟨_,df s,hg ▸ hm hs.1⟩
  · have he := increasing_between (f := fun s => -f s) h fun s hs =>
      ⟨_,(df s).neg,neg_nonneg.mpr ((hm hs.2).trans_eq hg)⟩
    simpa only [hf,neg_le_neg_iff] using he

def rem (t : ℝ) := (t^2-4*t+2)*exp t + (t^3+t^2+4*t-4) + 2*exp (-t)
def rem₁ (t : ℝ) := (t^2-2*t-2)*exp t + (3*t^2+2*t+4) - 2*exp (-t)
def rem₂ (t : ℝ) := (t^2-4)*exp t + (6*t+2) + 2*exp (-t)
def rem₃ (t : ℝ) := (t^2+2*t-4)*exp t + 6 - 2*exp (-t)
def rem₄ (t : ℝ) := (t^2+4*t-2)*exp t + 2*exp (-t)

theorem d_rem (t : ℝ) : HasDerivAt rem (rem₁ t) t := by
  have h := hasDerivAt_id' t
  convert (((((h.pow 2).sub (h.const_mul 4)).add_const 2).mul h.exp).add
    ((((h.pow 3).add (h.pow 2)).add (h.const_mul 4)).sub_const 4)).add
    (h.neg.exp.const_mul 2) using 1
  · rfl
  unfold rem₁
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.neg_apply]
  ring

theorem d_rem₁ (t : ℝ) : HasDerivAt rem₁ (rem₂ t) t := by
  have h := hasDerivAt_id' t
  convert (((((h.pow 2).sub (h.const_mul 2)).sub_const 2).mul h.exp).add
    ((((h.pow 2).const_mul 3).add (h.const_mul 2)).add_const 4)).sub
    (h.neg.exp.const_mul 2) using 1
  · rfl
  unfold rem₂
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.neg_apply]
  ring

theorem d_rem₂ (t : ℝ) : HasDerivAt rem₂ (rem₃ t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.pow 2).sub_const 4).mul h.exp).add
    ((h.const_mul 6).add_const 2)).add (h.neg.exp.const_mul 2) using 1
  · rfl
  unfold rem₃
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

theorem d_rem₃ (t : ℝ) : HasDerivAt rem₃ (rem₄ t) t := by
  have h := hasDerivAt_id' t
  convert (((((h.pow 2).add (h.const_mul 2)).sub_const 4).mul h.exp).add_const 6).sub
    (h.neg.exp.const_mul 2) using 1
  · rfl
  unfold rem₄
  simp only [Pi.pow_apply,Pi.add_apply,Pi.neg_apply]
  ring

theorem rem_nonneg (t : ℝ) : 0 ≤ rem t := by
  apply minimum_zero d_rem d_rem₁ (by norm_num [rem]) (by norm_num [rem₁]) _ t
  intro u
  apply minimum_zero d_rem₂ d_rem₃ (by norm_num [rem₂]) (by norm_num [rem₃]) _ u
  intro v
  have h := Real.add_one_le_exp (-v + -v)
  have he : exp (-v + -v) * exp v = exp (-v) := by rw [← exp_add]; ring_nf
  unfold rem₄
  nlinarith only [mul_le_mul_of_nonneg_right h (exp_pos v).le,he,
    mul_nonneg (sq_nonneg v) (exp_pos v).le]

end StrongAdditivity.Bloch
