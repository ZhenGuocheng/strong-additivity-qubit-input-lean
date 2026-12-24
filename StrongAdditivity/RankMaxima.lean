import StrongAdditivity.Criteria

/-! # The numerical support and channel ranks appearing in the paper -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]

def supportRanks (K : Submodule ℂ (B × E → ℂ)) : Set ℕ :=
  {n | ∃ v ∈ K, v ≠ 0 ∧ schmidtRank v = n}

/-- The maximum Schmidt rank on nonzero vectors. It is zero for the zero subspace. -/
def upperRank (K : Submodule ℂ (B × E → ℂ)) := sSup (supportRanks K)

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem supportRanks_bounded (K : Submodule ℂ (B × E → ℂ)) : BddAbove (supportRanks K) := by
  refine ⟨Fintype.card E,?_⟩
  rintro _ ⟨v,_,_,rfl⟩
  exact (coeff v).rank_le_card_width

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem upperRank_attained (K : Submodule ℂ (B × E → ℂ)) (h : K ≠ ⊥) :
    ∃ v ∈ K, v ≠ 0 ∧ schmidtRank v = upperRank K := by
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact Nat.sSup_mem (s := supportRanks K) ⟨_,v,hv,hn,rfl⟩ (supportRanks_bounded K)

theorem upperRank_state (ρ : State (B × E)) :
    ∃ v ∈ supp ρ, v ≠ 0 ∧ schmidtRank v = upperRank (supp ρ) := by
  refine upperRank_attained _ fun h => ?_
  have hp := rank_pos ρ
  rw [rank_eq_dim,h,finrank_bot] at hp
  exact (lt_irrefl 0) hp

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem upperRank_le (K : Submodule ℂ (B × E → ℂ)) (r : ℕ) :
    upperRank K ≤ r ↔ UpperRankLE K r := by
  constructor
  · intro h v hv
    by_cases hh : v = 0
    · subst v
      change (0 : Matrix B E ℂ).rank ≤ r
      rw [Matrix.rank_zero]
      exact Nat.zero_le _
    exact (le_csSup (supportRanks_bounded K) ⟨v,hv,hh,rfl⟩).trans h
  · intro h
    apply csSup_le'
    rintro _ ⟨v,hv,_,rfl⟩
    exact h v hv

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem upperRank_mono {K T : Submodule ℂ (B × E → ℂ)} (h : K ≤ T) :
    upperRank K ≤ upperRank T :=
  (upperRank_le _ _).mpr fun v hv => (upperRank_le _ _).mp le_rfl v (h hv)

theorem eligible_iff_ranks (ρ : State (B × E)) :
    Eligible ρ ↔ Module.finrank ℂ (supp ρ) ≤ 2 ∨ upperRank (supp ρ) ≤ 2 := by
  rw [Eligible,rank_eq_dim,upperRank_le]

def outputRanks (Φ : Channel A B) : Set ℕ :=
  Set.range fun x : PureVector A => (Φ.applyState x.state).matrix.rank

def maxOutputRank (Φ : Channel A B) := sSup (outputRanks Φ)

theorem outputRanks_bounded (Φ : Channel A B) : BddAbove (outputRanks Φ) := by
  refine ⟨Fintype.card B,?_⟩
  rintro _ ⟨x,rfl⟩
  exact Matrix.rank_le_card_width _

theorem maxOutputRank_attained [Nonempty A] (Φ : Channel A B) :
    ∃ x : PureVector A, (Φ.applyState x.state).matrix.rank = maxOutputRank Φ :=
  Nat.sSup_mem (s := outputRanks Φ) ⟨_,basisKet (Classical.arbitrary A),rfl⟩ (outputRanks_bounded Φ)

theorem maxOutputRank_le (Φ : Channel A B) (r : ℕ) :
    maxOutputRank Φ ≤ r ↔ PureOutputRankLE Φ r := by
  constructor
  · intro h x
    exact (le_csSup (outputRanks_bounded Φ) ⟨x,rfl⟩).trans h
  · intro h
    apply csSup_le'
    rintro _ ⟨x,rfl⟩
    exact h x

theorem maxOutputRank_image (V : ReferenceIsometry A (B × E)) :
    maxOutputRank V.outputChannel = upperRank (imageSpace V ⊤) := by
  have h (r : ℕ) : maxOutputRank V.outputChannel ≤ r ↔ upperRank (imageSpace V ⊤) ≤ r := by
    rw [maxOutputRank_le,upperRank_le,upperRank_image_top_iff]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

end StrongAdditivity
