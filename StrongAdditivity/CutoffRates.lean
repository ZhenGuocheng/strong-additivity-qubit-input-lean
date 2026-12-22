import StrongAdditivity.SampleLimit

/-! # Balancing the retained weights against the truncation loss -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}

def Separated (u : Regulation I) := u.p ≤ u.q^128

omit [Fintype I] in
theorem Separated.ratio (h : u.Separated) : u.ratio ≤ u.q^63 := by
  rw [Regulation.ratio,div_le_iff₀ u.q_pos,← pow_succ]
  apply Real.sqrt_le_iff.mpr
  rw [← pow_mul]
  exact ⟨pow_nonneg u.q_pos.le _,h⟩

omit [Fintype I] in
theorem Separated.gap_power (h : u.Separated) {k m : ℕ} (hkm : k ≤ m) :
    u.p^m ≤ (u.q^k)^63 := by
  rw [← pow_mul]
  apply (pow_le_pow_left₀ u.p_pos.le h m).trans
  rw [← pow_mul]
  exact pow_le_pow_of_le_one u.q_pos.le u.decay.le (by omega)

omit [Fintype I] in
theorem Separated.ratio_power (h : u.Separated) (k : ℕ) :
    u.ratio^k ≤ (u.q^k)^63 := by
  apply (pow_le_pow_left₀ u.ratio_pos.le h.ratio k).trans_eq
  rw [← pow_mul, ← pow_mul,Nat.mul_comm]

namespace Samples
variable (w : u.Samples K C)

theorem gap_power (ho : w.Optimal) (h : u.Separated) {k : ℕ → ℕ} {j : ℕ} (hk : k j ≤ (w j).n * j) :
    w.gap k j ≤ (1 + 4*u.ε*u.penaltyFactor) * (u.q^(k j))^63 := by
  apply (w.gap_le ho k j).trans
  rw [add_mul,one_mul]
  have h₁ : w.scale.x j ^ j ≤ (u.q^(k j))^63 := by
    change (u.p^(w j).n)^j ≤ _
    rw [← pow_mul]
    exact h.gap_power hk
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left (h.ratio_power _)
    (mul_nonneg (mul_nonneg (by norm_num) u.pos.le) u.penaltyFactor_pos.le))

theorem fast_q : w.scale.Fast (fun j => u.q ^ ((w j).n*j)) := by
  intro k
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one u.q_pos.le u.decay).eventually
    (gt_mem_nhds (pow_pos u.p_pos k))).exists
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [abs_of_pos (pow_pos u.q_pos _),Nat.mul_comm,pow_mul]
  change _ ≤ (u.p^(w j).n)^k
  rw [← pow_mul u.p, Nat.mul_comm _ k, pow_mul u.p]
  exact pow_le_pow_left₀ (pow_nonneg u.q_pos.le _) ((pow_le_pow_of_le_one u.q_pos.le
    u.decay.le hj).trans (le_of_lt hm)) _

end Samples
end StrongAdditivity.Regulation
