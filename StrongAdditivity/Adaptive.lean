import StrongAdditivity.CutoffRates

/-! # Choosing a finite cutoff after the comparison errors are known -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}

omit [Fintype I] in
theorem choose_weight (u : Regulation I) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (m : ℕ) :
    ∃ k : ℕ, k ≤ m ∧ a ≤ u.q^k ∧ u.q^k ≤ u.q^m + u.q⁻¹*a := by
  classical
  let S := (Finset.range (m+1)).filter fun k => a ≤ u.q^k
  have h₀ : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha'⟩
  let k := S.max' ⟨_,h₀⟩
  obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp (S.max'_mem ⟨_,h₀⟩)
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine ⟨k,hkm,hk',?_⟩
  rcases hkm.eq_or_lt with h|h
  · rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr u.q_pos.le) ha)
  apply le_add_of_nonneg_of_le (pow_nonneg u.q_pos.le _) ?_
  rw [← div_eq_inv_mul,le_div_iff₀ u.q_pos,← pow_succ]
  by_contra! hl
  have hb : k+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hl.le⟩
  exact (Nat.not_succ_le_self k) (Finset.le_max' S _ hb)

namespace Samples

variable (w : u.Samples K C)

structure Cut (w : u.Samples K C) where
  k : ℕ → ℕ
  le : ∀ j, k j ≤ (w j).n * j
  fast : w.scale.Fast (fun j => u.q^(k j))

def longCut : w.Cut := ⟨fun j => (w j).n*j,fun _ => le_rfl,w.fast_q⟩

theorem adaptive {f : ℕ → ℝ} (h : w.scale.Fast f) :
    ∃ d : w.Cut, ∀ᶠ j in atTop, |f j| ≤ u.q^(d.k j) := by
  choose k hk hl hu using fun j => u.choose_weight
    (le_min (abs_nonneg (f j)) zero_le_one) (min_le_right _ _) ((w j).n*j)
  have h' : w.scale.Fast fun j => u.q^(k j) := by
    apply (w.fast_q.add ((DecayScale.Moderate.const w.scale u.q⁻¹).mul_fast h.abs)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_pos (pow_pos u.q_pos _)]
    exact (hu j).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr u.q_pos.le)))
  refine ⟨⟨k,hk,h'⟩,?_⟩
  filter_upwards [h 0] with j hj
  rw [pow_zero] at hj
  exact (min_eq_left hj).symm.trans_le (hl j)

theorem adaptive_power {f : ℕ → ℝ} (h : w.scale.Fast f) (l : ℕ) :
    ∃ d : w.Cut, ∀ᶠ j in atTop, |f j| ≤ (u.q^(d.k j))^(2^l : ℕ) := by
  induction l generalizing f with
  | zero => simpa using w.adaptive h
  | succ l ih =>
    obtain ⟨d,hd⟩ := ih h.abs.sqrt
    refine ⟨d,?_⟩
    filter_upwards [hd] with j hj
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff] at hj
    rw [pow_succ,pow_mul]
    exact hj.2

end Samples
end StrongAdditivity.Regulation
