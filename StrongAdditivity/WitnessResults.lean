import StrongAdditivity.SchmidtBounds
import StrongAdditivity.Counterexamples

/-! # Necessary conditions on witnesses in Corollary 2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Only the two Schmidt supports enter the upper-rank tests. -/
theorem pure_witness (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (z : PureVector (A × C)) (h : Violation V.outputChannel W.outputChannel z.state) :
    Module.finrank ℂ (supp z.state.marginalA) = Module.finrank ℂ (supp z.state.marginalB) ∧
    3 ≤ schmidtRank z.amp ∧
    ¬ UpperRankLE (imageSpace V (supp z.state.marginalA)) 2 ∧
    ¬ UpperRankLE (imageSpace W (supp z.state.marginalB)) 2 := by
  obtain ⟨he,hs,hl,hr⟩ := necessary_ranks V W z h
  rw [← rank_eq_dim,rank_left] at hs
  rw [← upperRank_le,← upperRank_le]
  exact ⟨he,hs,not_le.mpr hl,not_le.mpr hr⟩

theorem mixed_witness (Φ : Channel A B) (Ψ : Channel C D) (τ : State (A × C))
    (h : Violation Φ Ψ τ) : ¬ SchmidtNumberLE τ 2 :=
  necessary_mixed two_block Φ Ψ τ h

theorem witness_supports (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) (h : Violation V.outputChannel W.outputChannel τ) :
    (3 ≤ τ.marginalA.matrix.rank ∧ ¬ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) ∧
    (3 ≤ τ.marginalB.matrix.rank ∧ ¬ UpperRankLE (imageSpace W (supp τ.marginalB)) 2) :=
  violation_supports two_block upper_two_pure V W τ h

theorem witness_dimensions (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) (h : Violation V.outputChannel W.outputChannel τ) :
    LargeDilation V ∧ LargeDilation W :=
  violation_dimensions two_block upper_two_pure V W τ h

/-- The two input, output and environment dimensions and the two Choi ranks. -/
theorem counterexample_dimensions [Nonempty A] [Nonempty C]
    (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (h : Smin (V.outputChannel.prod W.outputChannel) ≠ Smin V.outputChannel + Smin W.outputChannel) :
    LargeDilation V ∧ LargeDilation W := by
  obtain ⟨z,hz⟩ := (failure_iff _ _).mp h
  obtain ⟨he,hs,hl,hr⟩ := pure_witness V W z hz
  have hd : 3 ≤ Module.finrank ℂ (supp z.state.marginalA) := by
    rwa [← rank_eq_dim,rank_left]
  exact ⟨dimensions_of_high_rank V _ hd hl,dimensions_of_high_rank W _ (hd.trans_eq he) hr⟩

theorem counterexample_choi [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Smin (Φ.prod Ψ) ≠ Smin Φ + Smin Ψ) :
    3 ≤ Φ.map.choi.rank ∧ 3 ≤ Ψ.map.choi.rank :=
  failure_choi upper_two_pure Φ Ψ h

theorem full_support_of_rank (ρ : State A) (h : Fintype.card A ≤ ρ.matrix.rank) :
    supp ρ = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_dim, Module.finrank_pi]
  exact ρ.matrix.rank_le_card_width.antisymm h

/-- A violating input on a qutrit uses the whole first input space. -/
theorem qutrit_witness (V : ReferenceIsometry (Fin 3) (B × E)) (W : ReferenceIsometry C (D × F))
    (z : PureVector (Fin 3 × C)) (h : Violation V.outputChannel W.outputChannel z.state) :
    schmidtRank z.amp = 3 ∧ supp z.state.marginalA = ⊤ ∧ ¬ UpperRankLE (imageSpace V ⊤) 2 := by
  obtain ⟨_,hl,hu,_⟩ := pure_witness V W z h
  rw [← rank_left z] at hl
  have hs := full_support_of_rank _ ((Fintype.card_fin 3).trans_le hl)
  rw [hs] at hu
  rw [← rank_left]
  exact ⟨le_antisymm (z.state.marginalA.matrix.rank_le_card_width.trans
    (Fintype.card_fin 3).le) hl, hs, hu⟩

theorem unit_of_full_rank (M : Matrix A A ℂ) (h : Fintype.card A ≤ M.rank) : IsUnit M := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact M.rank_le_card_width.antisymm h

/-- For three qutrit spaces a violating pure input requires an invertible
coefficient matrix in the image of the first dilation. -/
theorem qutrit_invertible (V : ReferenceIsometry (Fin 3) (Fin 3 × Fin 3))
    (W : ReferenceIsometry C (D × F)) (z : PureVector (Fin 3 × C))
    (h : Violation V.outputChannel W.outputChannel z.state) :
    ∃ x : PureVector (Fin 3), IsUnit (coeff (liftKet V x).amp) := by
  have hu := (qutrit_witness V W z h).2.2
  rw [upperRank_image_iff] at hu
  push Not at hu
  obtain ⟨x, _, hx⟩ := hu
  rw [output_rank] at hx
  exact ⟨x, unit_of_full_rank _ ((Fintype.card_fin 3).trans_le hx)⟩

end StrongAdditivity
