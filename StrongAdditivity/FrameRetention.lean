import StrongAdditivity.MainResults
import StrongAdditivity.SixMatrix

/-! # Section S1 in the chosen orthonormal frame -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {B E D F I : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

theorem combined_matrix_entropy (V : ReferenceIsometry I (B × E))
    (y : PureVector (I × (D × F))) :
    matrixEntropy (combine (columns V) (blocks y)) = jointEnt V y := by
  have hu : hsSq (combine (columns V) (blocks y)) = 1 := by
    rw [← HS_sq,(columns_orthogonal V).HS_sq_combine]
    simpa only [one_mul,← tupleMass_eq] using blocks_unit y
  rw [matrixEntropy_unit _ hu,G_combine,neg_neg]

/-- With the frame fixed in advance, the coefficients realize both lower bounds
in Section S1. The Gram entries specify the order of the complex conjugations. -/
theorem rank_two_in_frame (z : PureVector ((B × E) × (D × F)))
    (hr : z.state.marginalA.matrix.rank = 2) (V : ReferenceIsometry (Fin 2) (B × E))
    (hv : supp z.state.marginalA = V.matrix.mulVecLin.range) :
    ∃ y : PureVector (Fin 2 × (D × F)),
      V.applyPureVector y = z ∧
      combine (columns V) (blocks y) =
        coeff (z.reindex (Equiv.prodProdProdComm B E D F)).amp ∧
      (∀ i, hsSq (blocks y i) = outcome y i ∧ 0 < outcome y i) ∧
      (∀ i j, y.state.marginalA.matrix i j = hsInner (blocks y j) (blocks y i)) ∧
      (∀ C, blockCost C (blocks y) = (C * y.state.marginalA.matrix).trace) ∧
      EF z.state.marginalB ≤ ∑ i, hsSq (blocks y i) * matrixEntropy (blocks y i) ∧
      EF z.state.marginalA ≤ klRoof V.outputChannel (outcome y) y.state.marginalA ∧
      klRoof V.outputChannel (outcome y) y.state.marginalA +
        ∑ i, hsSq (blocks y i) * matrixEntropy (blocks y i) ≤
        matrixEntropy (combine (columns V) (blocks y)) := by
  obtain ⟨y,rfl⟩ := expand_in V z hv.le
  have h := retained_kl_rank_two V y hr
  rw [apply_left,rank_lift] at hr
  have hp := positive_outcome_of_full_rank y hr
  refine ⟨y,rfl,combine_eq V y,fun i => ⟨blocks_mass y i,hp i⟩,
    block_gram y,fun C => blockCost_trace C y,?_,?_,?_⟩
  · rw [apply_right,← measured_matrix_entropy]
    exact EF_le_retained y
  · rw [apply_left,← msw_roof]
    exact outputRoof_le_kl V.outputChannel hp _
  · rw [combined_matrix_entropy,← measured_matrix_entropy]
    exact h

/-- The retained average in the two-block expansion for any orthonormal
pair spanning the marginal support. -/
theorem retained_matrices (z : PureVector ((B × E) × (D × F)))
    (hr : z.state.marginalA.matrix.rank = 2) (K : Fin 2 → Matrix B E ℂ)
    (hk : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix (Fin 2)) i j)
    (hv : supp z.state.marginalA = (isometryOfFrame K hk).matrix.mulVecLin.range) :
    ∃ Y : Fin 2 → Matrix D F ℂ,
      combine K Y = coeff (z.reindex (Equiv.prodProdProdComm B E D F)).amp ∧
      tupleMass Y = 1 ∧ (∀ i, 0 < hsSq (Y i)) ∧
      EF z.state.marginalB ≤ ∑ i, hsSq (Y i) * matrixEntropy (Y i) ∧
      EF z.state.marginalA + ∑ i, hsSq (Y i) * matrixEntropy (Y i) ≤
        matrixEntropy (combine K Y) := by
  obtain ⟨y,_,he,hp,_,_,hd,hk',hl⟩ := rank_two_in_frame z hr _ hv
  refine ⟨blocks y,he,blocks_unit y,fun i => ?_,hd,(add_le_add_left hk' _).trans hl⟩
  rw [(hp i).1]
  exact (hp i).2

end StrongAdditivity
