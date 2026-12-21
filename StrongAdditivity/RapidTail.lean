import StrongAdditivity.TraceTail
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Decay faster than any geometric rate along a geometric sequence of scales -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem tail_after {D E : CMatrix A} (hd : 0 ≤ D) (he : 0 ≤ E)
    {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) {N : ℕ}
    (hb : ∀ k ≥ N, 4 * δ k * p ≤ (1-p)*r) (n : ℕ)
    (hc : ∀ k < n, GreenControl D ((p ^ (k+1)) • E) (δ k)) :
    excess D E (p^n) ≤ r^(n-N) * E.trace.re := by
  have hn : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp he).trace_nonneg.1
  induction n with
  | zero => simpa using excess_le hd he (show 0 ≤ p^0 by simp)
  | succ n ih =>
    by_cases h : n < N
    · rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt h), pow_zero, one_mul]
      exact (excess_le hd he (pow_nonneg hp.le _)).trans
        (mul_le_of_le_one_left hn (pow_le_one₀ hp.le hp'.le))
    · have hh := le_of_not_gt h
      have h₁ := ih (fun k hk => hc k (by omega))
      have hc' := hc n (by omega)
      rw [pow_succ'] at hc' ⊢
      have h₂ := excess_step hd he hp hp' (pow_pos hp n) (hδ n) hc'
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hp')
      rw [Nat.succ_sub hh, pow_succ']
      apply h₂.trans
      have h₃ := mul_le_mul (hb n hh) h₁ (excess_nonneg _ _ _)
        (mul_nonneg (sub_nonneg.mpr hp'.le) hr.le)
      exact h₃.trans_eq (by ring)

theorem rapid_excess {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (h₀ : Tendsto δ atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (D E : CMatrix A),
      0 ≤ D → 0 ≤ E → ∀ n : ℕ,
      (∀ k < n, GreenControl D ((p ^ (k+1)) • E) (δ k)) →
      excess D E (p^n) ≤ C * r^n * E.trace.re := by
  have hl : Tendsto (fun k => 4 * δ k * p) atTop (𝓝 0) := by
    simpa using (h₀.const_mul (4 : ℝ)).mul_const p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (ge_mem_nhds (mul_pos (sub_pos.mpr hp') hr)))
  refine ⟨(min r 1)⁻¹ ^ N, by positivity, ?_⟩
  intro A _ _ D E hd he n hc
  have hs : 0 < min r 1 := lt_min hr zero_lt_one
  have hy : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp he).trace_nonneg.1
  refine (tail_after hd he hp hp' hr hδ hN n hc).trans (mul_le_mul_of_nonneg_right ?_ hy)
  rw [inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (pow_pos hs _)).mpr
  calc
    r ^ (n - N) * min r 1 ^ N ≤ r ^ (n - N) * min r 1 ^ (min n N) := by
      have hle := pow_le_pow_of_le_one hs.le (min_le_right _ _) (min_le_right n N)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ r ^ (n - N) * r ^ (min n N) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (min_le_left _ _) _) (by positivity)
    _ = r ^ n := by rw [← pow_add, show n - N + min n N = n by omega]

end StrongAdditivity
