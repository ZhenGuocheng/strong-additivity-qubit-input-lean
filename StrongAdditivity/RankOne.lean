import StrongAdditivity.Expansion
import StrongAdditivity.Strong

/-! # The one-dimensional support case -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem rank_pos (ρ : State A) : 0 < ρ.matrix.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h : supp ρ = ⊥ := Submodule.finrank_eq_zero.mp hz
  obtain ⟨x, hx⟩ := exists_ket_mem ρ
  rw [h, Submodule.mem_bot] at hx
  have hn := ket_norm x
  simp [hx] at hn

theorem ket_ext {x y : PureVector A} (h : x.amp = y.amp) : x = y := by
  cases x
  cases y
  exact (PureVector.mk.injEq _ _ _ _).mpr h

/-- A pure state of Schmidt rank one is a product, including its phase. -/
theorem factor_rank_one (z : PureVector (A × B)) (hr : z.state.marginalA.matrix.rank ≤ 1) :
    ∃ (x : PureVector A) (y : PureVector B), z = x.prod y := by
  have hc : Fintype.card Unit = z.state.marginalA.matrix.rank := by
    rw [Fintype.card_unit]
    exact le_antisymm (rank_pos _) hr
  obtain ⟨V, u, rfl⟩ := rank_expansion z hc
  let y : PureVector B := ⟨fun j => u.amp ((), j), by
    have h := u.trace_rankOne_eq_one
    simpa [rankOneMatrix_trace, dotProduct, Fintype.sum_prod_type] using h⟩
  refine ⟨liftKet V (basisKet ()), y, ?_⟩
  apply ket_ext
  ext p
  simp [ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, liftKet, basisKet,
    y, Matrix.mulVec, dotProduct]

theorem pure_rank_one_equality (z : PureVector ((B × E) × (D × F)))
    (hr : z.state.marginalA.matrix.rank ≤ 1) :
    EF z.state.marginalA + EF z.state.marginalB = entropy (groupPairs z.state).marginalA := by
  obtain ⟨x, y, rfl⟩ := factor_rank_one z hr
  rw [PureVector.prod_state, prod_left, prod_right, EF_pure, EF_pure]
  change _ = entropy (pairProd x.state y.state).marginalA
  rw [pairProd_left, entropy_prod]

theorem strong_rank_one (ω : State ((B × E) × (D × F))) (hr : ω.marginalA.matrix.rank ≤ 1) :
    StrongBound ω :=
  strong_of_pure_on_support ω fun z hz => (pure_rank_one_equality z ((rank_mono hz).trans hr)).le

theorem EF_add_rank_one (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 1) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  EF_add_of_strong ρ σ (strong_rank_one _ (by rw [prod_left]; exact hr))

end StrongAdditivity
