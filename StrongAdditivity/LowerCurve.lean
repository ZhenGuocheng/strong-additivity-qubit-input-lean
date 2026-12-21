import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Lower bounds on the symmetric second difference at a point -/

noncomputable section
namespace StrongAdditivity
open Filter Topology Set

def LowerCurve (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b < a, ∀ᶠ t in 𝓝 (0 : ℝ), f 0 + t^2*b ≤ (f t + f (-t))/2

namespace LowerCurve
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem weaken (h : LowerCurve f a) (hb : b ≤ a) : LowerCurve f b :=
  fun _ hc => h _ (hc.trans_le hb)

theorem compare (h : LowerCurve f a)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), f t + f (-t) - 2*f 0 ≤ g t + g (-t) - 2*g 0) :
    LowerCurve g a := by
  intro c hc
  filter_upwards [he,h c hc] with t ht hv
  linarith

theorem add (h : LowerCurve f a) (h' : LowerCurve g b) :
    LowerCurve (fun t => f t + g t) (a+b) := by
  intro c hc
  filter_upwards [h ((c+a-b)/2) (by linarith), h' ((c+b-a)/2) (by linarith)] with t ht hv
  linarith

theorem const (x : ℝ) : LowerCurve (fun _ => x) 0 := by
  intro b hb
  exact Eventually.of_forall fun t => by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hb.le]

theorem mul_const (h : LowerCurve f a) {r : ℝ} (hr : 0 ≤ r) :
    LowerCurve (fun t => r * f t) (r*a) := by
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp only [zero_mul]; exact const 0
  intro c hc
  filter_upwards [h (c/r) ((div_lt_iff₀ hr).mpr (by linarith))] with t ht
  have hu := mul_le_mul_of_nonneg_left ht hr.le
  rw [mul_add, ← mul_assoc, mul_comm r (t^2), mul_assoc, mul_div_cancel₀ _ hr.ne'] at hu
  linarith

theorem sum {I : Type} {F : I → ℝ → ℝ} {c : I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, LowerCurve (F i) (c i)) :
    LowerCurve (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem nonpos (h : LowerCurve f a) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0) : a ≤ 0 := by
  by_contra! ha
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using!
    (continuousAt_id (x := (0:ℝ))).neg.tendsto
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
    filter_upwards [h (a/2) (by linarith), hm, hn.eventually hm] with t ht hp hq
    by_contra ht'
    have hs : 0 < t^2 * (a/2) := by positivity
    linarith
  obtain ⟨t,ht,ht'⟩ := ((hu.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ)))).exists
  exact ht' ht

theorem of_deriv {v : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (v t) t)
    (hv : HasDerivAt v (2*a) 0) : LowerCurve f a := by
  intro b hb
  let F := fun t : ℝ => f t - t * v 0 - t^2*b
  let V := fun t : ℝ => v t - v 0 - 2*t*b
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (V t) t := by
    filter_upwards [hf] with t ht
    simpa [F,V] using! (ht.sub ((hasDerivAt_id' t).mul_const (v 0))).sub
      (((hasDerivAt_id' t).pow 2).mul_const b)
  have he : deriv F =ᶠ[𝓝 (0 : ℝ)] V := hh.mono fun _ h => h.deriv
  have hc := ((hv.sub_const (v 0)).sub (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b))
  have hd : HasDerivAt (deriv F) (2*a-2*b) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa only [V, mul_one] using! hc
  have hl : IsLocalMin F 0 := isLocalMin_of_deriv_deriv_pos
    (by rw [hd.deriv]; linarith) (by rw [he.eq_of_nhds]; simp [V]) hh.self_of_nhds.continuousAt
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using!
    (continuousAt_id (x := (0:ℝ))).neg.tendsto
  change ∀ᶠ t in 𝓝 (0 : ℝ), F 0 ≤ F t at hl
  filter_upwards [hl, hn.eventually hl] with t ht hn'
  dsimp only [F] at ht hn'
  linarith

end LowerCurve
end StrongAdditivity
