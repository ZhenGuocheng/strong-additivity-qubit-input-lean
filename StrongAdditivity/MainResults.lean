import StrongAdditivity.SchmidtBounds

/-! # The two alternatives in Theorem 1 and Corollaries 2–5 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- A joint-rank or upper-Schmidt-rank condition on a single marginal
suffices for every four-party extension of that marginal. -/
theorem strong_at (ρ : State (B × E)) (h : Eligible ρ) : StrongAt ρ :=
  fun ω he => strong_eligible ω (he.symm ▸ h)

/-- The inequality retaining the average in the chosen orthonormal frame. -/
theorem retained_two (V : ReferenceIsometry (Fin 2) (B × E))
    (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y :=
  rank_two_retained two_block V y hr

theorem rank_one_retained_exact (y : PureVector (A × (D × F)))
    (hr : y.state.marginalA.matrix.rank ≤ 1) :
    retained y = EF y.state.marginalB := by
  obtain ⟨a,u,he⟩ := factor_rank_one y hr
  have hu : y.state.marginalB = u.state := by rw [he,PureVector.prod_state,prod_right]
  rw [hu,EF_pure,retained]
  refine Eq.trans ?_ ((outcome y).mean_const _)
  apply Finset.sum_congr rfl
  intro i _
  rcases ((outcome y).nonneg i).eq_or_lt with hi | hi
  · rw [← hi,zero_mul,zero_mul]
  have hm := (outcome y).ket_mem_mix (branch y) hi
  rw [branch_ensemble,hu] at hm
  rw [pure_eq_of_mem hm]

/-- In a rank-one marginal the penalty vanishes on its only pure state.
The retained average then gives equality. -/
theorem rank_one_kl_exact (V : ReferenceIsometry A (B × E)) (y : PureVector (A × (D × F)))
    (hp : ∀ i, 0 < outcome y i) (hr : y.state.marginalA.matrix.rank ≤ 1) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y = jointEnt V y := by
  obtain ⟨a,u,he⟩ := factor_rank_one y hr
  have hw : y.state.marginalA = a.state := by rw [he,PureVector.prod_state,prod_left]
  have hd : diagProb a.state = outcome y := by rw [← hw,diag_eq_outcome]
  have hk : klRoof V.outputChannel (outcome y) y.state.marginalA =
      EF (V.applyPureVector y).state.marginalA := by
    rw [apply_left,← msw_roof,hw,klRoof,outputRoof]
    rw [roof_pure (penalized_continuous V.outputChannel hp)
      (fun x z e => by simp only [penalized,signal,e]),
      roof_pure (signal_continuous V.outputChannel) (fun x z e => by simp only [signal,e])]
    rw [penalized,hd,divergence_identity _ _ hp,shannon]
    simp
  rw [hk,rank_one_retained_exact y hr,← apply_right V y]
  exact pure_rank_one_equality _ (by rw [apply_left,rank_lift]; exact hr)

/-- The supporting Hermitian matrix at the rank-two state yields inequality (kl)
in every orthonormal frame of the support. -/
theorem retained_kl_rank_two (V : ReferenceIsometry (Fin 2) (B × E))
    (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y := by
  rw [apply_left,rank_lift] at hr
  exact supported_kl V y hr (two_block V y)

/-- The stronger form with classical relative entropy, including rank one
when both probabilities are positive. -/
theorem retained_two_kl (V : ReferenceIsometry (Fin 2) (B × E))
    (y : PureVector (Fin 2 × (D × F))) (hp : ∀ i, 0 < outcome y i) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y := by
  have hr : y.state.marginalA.matrix.rank ≤ 2 :=
    y.state.marginalA.matrix.rank_le_card_width.trans (Fintype.card_fin 2).le
  rcases hr.eq_or_lt with h|h
  · apply retained_kl_rank_two V y
    rw [apply_left,rank_lift,h]
  · exact (rank_one_kl_exact V y hp (Nat.le_of_lt_succ h)).le

theorem eligible_channel (Φ : Channel A B)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) : StrongChannel Φ := by
  have he (ρ : State A) : Eligible (liftState Φ.krausStinespring ρ) := by
    apply (eligible_lift_iff _ _).mpr
    rcases h with h|h
    · exact Or.inl (ρ.matrix.rank_le_card_width.trans h)
    · right
      rw [upperRank_image_iff,Channel.krausStinespring_outputChannel]
      exact fun x _ => h x
  have hh := strongChannel_of_lift Φ.krausStinespring (fun ρ => strong_at _ (he ρ))
  rwa [Channel.krausStinespring_outputChannel] at hh

/-- Corollary 2. The partner has unrestricted finite dimensions. -/
theorem corollary_two [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  minimum_by_supports Φ Ψ (h.imp_right (maxOutputRank_le Φ 2).mpr)

/-- Corollary 3. -/
theorem corollary_three (ρ : State (B × E)) (h : Eligible ρ) (σ : State (D × F)) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  StrongAt.add (strong_at ρ h) σ

/-- Corollary 4, including an arbitrary second factor. -/
theorem corollary_four (ρ : State (B × E)) (h : Eligible ρ) (σ : State (D × F)) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  ⟨EC_single ρ (strong_at ρ h),EC_add ρ (strong_at ρ h) σ⟩

/-- Corollary 4 for correlated states. -/
theorem corollary_four_correlated (ω : State ((B × E) × (D × F))) (h : Eligible ω.marginalA) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  EC_correlated ω (strong_at _ h)

/-- The fixed-average inequality with the mutual information term. -/
theorem fixed_with_mutual (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB -
        mutualNats ((V.outputChannel.prod Ψ).applyState τ) := by
  have hh := fixedChi_strong V Ψ.krausStinespring τ
    (strong_at _ ((eligible_lift_iff V τ.marginalA).mpr h) _
      (lift_left V Ψ.krausStinespring τ))
  rwa [Channel.krausStinespring_outputChannel] at hh

/-- Corollary 5, local to the support of the given average input. -/
theorem corollary_five_local (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB :=
  (fixed_with_mutual V Ψ τ h).trans (sub_le_self _ (mutual_nonneg _))

theorem corollary_five_fixed (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB :=
  (eligible_channel Φ h).fixed_le Ψ τ

/-- The block identity at every finite length, before passing to the HSW limit. -/
theorem eligible_block_chi [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) (n : ℕ) :
    blockChi (Φ.prod Ψ) n = n * chi Φ + blockChi Ψ n :=
  (eligible_channel Φ h).blockChi_add Ψ n

/-- Corollary 5, one-shot Holevo information and operational classical capacity in nats. -/
theorem corollary_five [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D) (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  (eligible_channel Φ h).communication Ψ

end StrongAdditivity
