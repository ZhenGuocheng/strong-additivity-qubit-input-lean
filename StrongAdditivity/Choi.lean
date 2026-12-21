import StrongAdditivity.Criteria

/-!
# Choi and environment rank bounds

A pure output matrix is a compression of the Choi matrix by the input
amplitudes. This proves the needed bound without assuming that the
chosen Stinespring environment is minimal.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

def choiSlice (x : PureVector A) (B : Type) [DecidableEq B] : Matrix B (A × B) ℂ :=
  Matrix.of fun b p => if b = p.2 then x.amp p.1 else 0

theorem output_is_choi_slice (Φ : Channel A B) (x : PureVector A) :
    (Φ.applyState x.state).matrix = choiSlice x B * Φ.map.choi * (choiSlice x B)ᴴ := by
  change Φ.map x.state.matrix = _
  rw [MatrixMap.map_eq_sum_single]
  ext b b'
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, choiSlice, MatrixMap.choi,
    apply_ite (starRingEnd ℂ), mul_ite, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem output_rank_le_choi (Φ : Channel A B) (x : PureVector A) :
    (Φ.applyState x.state).matrix.rank ≤ Φ.map.choi.rank := by
  rw [output_is_choi_slice]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem output_rank_le_environment (V : ReferenceIsometry A (B × E)) (x : PureVector A) :
    (V.outputChannel.applyState x.state).matrix.rank ≤ Fintype.card E := by
  rw [output_rank]
  exact Matrix.rank_le_card_width _

/-- The dimension conclusion in Corollary 2, for a specified input support.
It applies separately to every environment realizing the same channel. -/
theorem dimensions_of_high_rank (V : ReferenceIsometry A (B × E))
    (X : Submodule ℂ (A → ℂ)) (ha : 3 ≤ Module.finrank ℂ X)
    (hu : ¬ UpperRankLE (imageSpace V X) 2) :
    3 ≤ Fintype.card A ∧ 3 ≤ Fintype.card B ∧ 3 ≤ Fintype.card E ∧
      3 ≤ V.outputChannel.map.choi.rank := by
  rw [upperRank_image_iff] at hu
  push Not at hu
  obtain ⟨x, _, hx⟩ := hu
  refine ⟨?_, Nat.le_trans hx ?_ , ?_, ?_⟩
  · have h := ha.trans (Submodule.finrank_le X)
    rwa [Module.finrank_pi] at h
  · exact Matrix.rank_le_card_width _
  · exact Nat.le_trans hx (output_rank_le_environment V x)
  · exact Nat.le_trans hx (output_rank_le_choi _ x)

end StrongAdditivity
