import StrongAdditivity.RankTwo
import StrongAdditivity.Discard

/-! # State and channel rank criteria -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Strong superadditivity for all extensions of one fixed marginal. -/
def StrongAt (ρ : State (B × E)) : Prop :=
  ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (ω : State ((B × E) × (D × F))), ω.marginalA = ρ → StrongBound ω

theorem StrongAt.add {ρ : State (B × E)} (h : StrongAt ρ) (σ : State (D × F)) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  EF_add_of_strong ρ σ (h _ (prod_left ρ σ))

theorem strongAt_rank_one (ρ : State (B × E)) (hr : ρ.matrix.rank ≤ 1) : StrongAt ρ := by
  intro D F _ _ _ _ ω he
  apply strong_rank_one
  rwa [he]

theorem strongAt_zero (ρ : State (B × E)) (hz : EF ρ = 0) : StrongAt ρ := by
  intro D F _ _ _ _ ω he
  apply strong_of_zero
  rwa [he]

theorem strongAt_upper_one (ρ : State (B × E)) (hu : UpperRankLE (supp ρ) 1) : StrongAt ρ :=
  strongAt_zero ρ (EF_zero_upper_one ρ hu)

theorem strongAt_rank_two (h : TwoBlockEstimate) (ρ : State (B × E))
    (hr : ρ.matrix.rank ≤ 2) : StrongAt ρ := by
  intro D F _ _ _ _ ω he
  exact strong_rank_two_of_scalar h ω (by rwa [he])

/-- The separate, bounded-Schmidt-rank pure-state problem in Theorem 1B. -/
def UpperTwoPure : Prop :=
  ∀ {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (z : PureVector ((B × E) × (D × F))), UpperRankLE (supp z.state.marginalA) 2 → PureBound z

theorem strongAt_upper_two (h : UpperTwoPure) (ρ : State (B × E))
    (hu : UpperRankLE (supp ρ) 2) : StrongAt ρ := by
  intro D F _ _ _ _ ω he
  apply strong_of_pure_on_support
  intro z hz
  rw [he] at hz
  exact h z (fun x hx => hu x (hz hx))

theorem strongAt_of_eligible (hA : TwoBlockEstimate) (hB : UpperTwoPure)
    (ρ : State (B × E)) (hr : Eligible ρ) : StrongAt ρ :=
  by
    intro D F _ _ _ _ ω he
    rcases hr with hr | hr
    · exact strongAt_rank_two hA ρ hr ω he
    · exact strongAt_upper_two hB ρ hr ω he

/-- Pure-output rank bound `ν(Φ) ≤ r`, expressed without maximizers. -/
def PureOutputRankLE (Φ : Channel A B) (r : ℕ) : Prop :=
  ∀ x : PureVector A, (Φ.applyState x.state).matrix.rank ≤ r

theorem output_rank (V : ReferenceIsometry A (B × E)) (x : PureVector A) :
    (V.outputChannel.applyState x.state).matrix.rank = schmidtRank (liftKet V x).amp := by
  rw [output_eq_left, ← liftKet_state, rank_left]

theorem upperRank_iff_kets (K : Submodule ℂ (B × E → ℂ)) (r : ℕ) :
    UpperRankLE K r ↔ ∀ x : PureVector (B × E), x.amp ∈ K → schmidtRank x.amp ≤ r := by
  constructor
  · exact fun h x hx => h _ hx
  · intro h v hv
    by_cases hz : v = 0
    · rw [hz, schmidtRank, show coeff (0 : B × E → ℂ) = 0 from rfl, Matrix.rank_zero]
      exact Nat.zero_le _
    have hp : 0 < mass v := lt_of_le_of_ne (mass_nonneg v) (fun h => hz ((mass_zero_iff v).mp h.symm))
    let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
    let x := PureVector.normalize v hp
    have he : x.amp = c • v := rfl
    have hm : x.amp ∈ K := he.symm ▸ K.smul_mem c hv
    have hr := h x hm
    rw [he, schmidtRank, show coeff (c • v) = c • coeff v from rfl,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)] at hr
    exact hr

/-- The subspace criterion on any input support, including a proper subspace. -/
theorem upperRank_image_iff (V : ReferenceIsometry A (B × E))
    (X : Submodule ℂ (A → ℂ)) (r : ℕ) :
    UpperRankLE (imageSpace V X) r ↔
      ∀ x : PureVector A, x.amp ∈ X → (V.outputChannel.applyState x.state).matrix.rank ≤ r := by
  rw [upperRank_iff_kets]
  constructor
  · intro h x hx
    rw [output_rank]
    exact h _ ⟨x.amp, hx, rfl⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := pullback_ket V X y hy
    exact (output_rank V x).symm.trans_le (h x hx)

theorem upperRank_image_top_iff (V : ReferenceIsometry A (B × E)) (r : ℕ) :
    UpperRankLE (imageSpace V ⊤) r ↔ PureOutputRankLE V.outputChannel r := by
  rw [upperRank_image_iff, PureOutputRankLE]
  simp

theorem eligible_lift_iff (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    Eligible (liftState V ρ) ↔
      ρ.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp ρ)) 2 := by
  rw [Eligible, rank_lift, supp_lift]

end StrongAdditivity
