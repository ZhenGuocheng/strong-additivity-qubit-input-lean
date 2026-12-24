import StrongAdditivity.CostMixture

/-! # Convexity of the regularized formation entropy -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open Filter Topology
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {p a b c d : ℝ}

theorem inner_exchange {C D E F G H : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (τ : State (C × D)) (ρ : State (A × B)) (σ : State (E × F)) (ω : State (G × H)) :
    EF (pairProd τ (pairProd ρ (pairProd σ ω))) =
      EF (pairProd τ (pairProd σ (pairProd ρ ω))) := by
  rw [← ((locallySame_assoc ρ σ ω).pair_left τ).formation, pairProd_comm ρ σ,
    pairProd_relabel_left, pairProd_relabel_right, EF_relabel,
    ((locallySame_assoc σ ρ ω).pair_left τ).formation]

theorem binary_prefix (ρ σ : State (A × B)) (h : 0 ≤ p) (h' : p ≤ 1)
    (hρ : ∀ n : ℕ, blockEF ρ n ≤ n*a + b) (hσ : ∀ n : ℕ, blockEF σ n ≤ n*c + d)
    (n k m : ℕ) :
    EF (pairProd ((State.binaryMix p ρ σ h h').tensorPowerBipartite n)
        (pairProd (ρ.tensorPowerBipartite k) (σ.tensorPowerBipartite m))) ≤
      (k*a + b + (m*c + d)) + n*((1-p)*a + p*c) := by
  induction n generalizing k m with
  | zero =>
    rw [power_tail_zero, Nat.cast_zero, zero_mul, add_zero]
    exact (EF_subadditive _ _).trans (add_le_add (hρ k) (hσ m))
  | succ n ih =>
    rw [power_tail_succ]
    apply (mix_tail h h' ρ σ _).trans
    let τ := (State.binaryMix p ρ σ h h').tensorPowerBipartite n
    rw [EF_exchange ρ, EF_exchange σ,
      ← ((locallySame_assoc ρ (ρ.tensorPowerBipartite k) (σ.tensorPowerBipartite m)).pair_left τ).formation,
      inner_exchange τ σ]
    have hl := mul_le_mul_of_nonneg_left (ih (k+1) m) (sub_nonneg.mpr h')
    have hr := mul_le_mul_of_nonneg_left (ih k (m+1)) h
    simp only [power_succ, Nat.cast_succ] at hl hr
    rw [Nat.cast_succ]
    exact (add_le_add hl hr).trans_eq (by ring)

theorem affine_limit (ρ : State (A × B)) (b a : ℝ)
    (ha : ∀ n : ℕ, blockEF ρ n ≤ b + n*a) : EC ρ ≤ a := by
  have ht : Tendsto (fun n : ℕ => b / (n:ℝ) + a) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := b) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const a
  apply le_of_tendsto_of_tendsto (EC_limit ρ) ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by positivity
  have hl := div_le_div_of_nonneg_right (ha n) hp.le
  rwa [add_div, mul_div_cancel_left₀ _ hp.ne'] at hl

theorem convex (ρ σ : State (A × B)) (h : 0 ≤ p) (h' : p ≤ 1) :
    EC (State.binaryMix p ρ σ h h') ≤ (1-p) * EC ρ + p * EC σ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨b,hb⟩ := affine ρ (lt_add_of_pos_right (EC ρ) hε)
  obtain ⟨d,hd⟩ := affine σ (lt_add_of_pos_right (EC σ) hε)
  apply affine_limit _ (b+d)
  intro n
  have hx := binary_prefix ρ σ h h' hb hd n 0 0
  let τ := (State.binaryMix p ρ σ h h').tensorPowerBipartite n
  have hz : EF (pairProd τ (pairProd (ρ.tensorPowerBipartite 0) (σ.tensorPowerBipartite 0))) =
      blockEF (State.binaryMix p ρ σ h h') n := by
    rw [unitPair_zero, unitPair_zero]
    exact (((unit_pair_left unitPair).pair_left τ).formation).trans (EF_unit_right τ)
  rw [hz, Nat.cast_zero, zero_mul, zero_add, zero_mul, zero_add] at hx
  apply hx.trans_eq
  ring

end MarginalCost

end StrongAdditivity
