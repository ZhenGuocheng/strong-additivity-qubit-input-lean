import StrongAdditivity.Peeling

/-!
# Corollary 4

The finite-copy inequalities imply the formulas for regularized formation
cost in nats. `Preparation.operational_eq` and `Preparation.singlet_nats`
identify this quantity with the cost of local preparation.
-/

noncomputable section
namespace StrongAdditivity
open QIT Filter
open scoped Topology

/-- Divide by the copy number only on the positive tail. -/
theorem regularized_add {u v : ℕ → ℝ} {a b c : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 b))
    (he : ∀ n, u n = n * c + v n) : a = c + b := by
  apply tendsto_nhds_unique hu
  refine (tendsto_const_nhds.add hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [he, add_div, mul_div_cancel_left₀ _ hn']

theorem regularized_lower {u v : ℕ → ℝ} {a b c : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => v n / n) atTop (𝓝 b))
    (he : ∀ n, n * c + v n ≤ u n) : c + b ≤ a := by
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add hv) hu
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  have h := div_le_div_of_nonneg_right (he n) hn'.le
  rwa [add_div, mul_div_cancel_left₀ _ hn'.ne'] at h

theorem regularized_single {u : ℕ → ℝ} {a c : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 a))
    (he : ∀ n, u n = n * c) : a = c := by
  apply tendsto_nhds_unique hu
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [he, mul_div_cancel_left₀ _ hn']

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem EC_add (ρ : State (B × E)) (h : StrongAt ρ) (σ : State (D × F)) :
    EC (pairProd ρ σ) = EF ρ + EC σ :=
  regularized_add (EC_limit _) (EC_limit _) (blockEF_add ρ h σ)

/-- Tensoring each copy with a one-dimensional pair changes no formation cost,
even in the presence of an arbitrary tail. -/
theorem unit_partner_tail (ρ : State (B × E)) (n : ℕ) :
    ∀ {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (τ : State (G × H)),
      EF (pairProd ((pairProd ρ unitPair).tensorPowerBipartite n) τ) =
        EF (pairProd (ρ.tensorPowerBipartite n) τ) := by
  induction n with
  | zero =>
    intro G H _ _ _ _ τ
    rw [power_tail_zero, power_tail_zero]
  | succ n ih =>
    intro G H _ _ _ _ τ
    rw [power_tail_succ, power_tail_succ, EF_pairProd_assoc ρ unitPair,
      EF_exchange ρ unitPair, EF_unit_left, EF_exchange ρ, ih, EF_exchange ρ]

theorem blockEF_unit_partner (ρ : State (B × E)) (n : ℕ) :
    blockEF (pairProd ρ unitPair) n = blockEF ρ n := by
  have he := unit_partner_tail ρ n unitPair
  rw [EF_unit_right, EF_unit_right] at he
  exact he

theorem EC_unit_partner (ρ : State (B × E)) :
    EC (pairProd ρ unitPair) = EC ρ := by
  apply tendsto_nhds_unique (EC_limit _)
  exact (EC_limit ρ).congr' (Eventually.of_forall fun n =>
    congrArg (fun x : ℝ => x / (n : ℝ)) (blockEF_unit_partner ρ n).symm)

theorem blockEF_unit (n : ℕ) : blockEF unitPair n = 0 := by
  induction n with
  | zero =>
    rw [blockEF, unitPair_zero]
    exact EF_unit
  | succ n ih =>
    change EF (pairProd unitPair (unitPair.tensorPowerBipartite n)) = _
    rw [EF_unit_left]
    exact ih

theorem EC_unit : EC unitPair = 0 :=
  regularized_single (u := blockEF unitPair) (EC_limit _) fun n => by rw [blockEF_unit, mul_zero]

/-- Specialize the product formula to a one-dimensional partner. -/
theorem EC_single (ρ : State (B × E)) (h : StrongAt ρ) : EC ρ = EF ρ := by
  rw [← EC_unit_partner ρ, EC_add ρ h, EC_unit, add_zero]

theorem EC_correlated (ω : State ((B × E) × (D × F))) (h : StrongAt ω.marginalA) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  regularized_lower (EC_limit _) (EC_limit _) (blockEF_correlated ω h)

theorem EC_rank_two (hs : TwoBlockEstimate) (ρ : State (B × E)) (hr : ρ.matrix.rank ≤ 2) :
    EC ρ = EF ρ :=
  EC_single ρ (strongAt_rank_two hs ρ hr)

theorem EC_eligible (hs : TwoBlockEstimate) (hu : UpperTwoPure) (ρ : State (B × E))
    (hρ : Eligible ρ) (σ : State (D × F)) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  ⟨EC_single ρ (strongAt_of_eligible hs hu ρ hρ), EC_add ρ (strongAt_of_eligible hs hu ρ hρ) σ⟩

theorem EC_correlated_eligible (hs : TwoBlockEstimate) (hu : UpperTwoPure)
    (ω : State ((B × E) × (D × F))) (h : Eligible ω.marginalA) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  EC_correlated ω (strongAt_of_eligible hs hu _ h)

theorem EC_zero_formation (ρ : State (B × E)) (h : EF ρ = 0) (σ : State (D × F)) :
    EC ρ = 0 ∧ EC (pairProd ρ σ) = EC σ := by
  rw [EC_add ρ (strongAt_zero ρ h), EC_single ρ (strongAt_zero ρ h), h, zero_add]
  exact ⟨rfl, rfl⟩

end StrongAdditivity
