import StrongAdditivity.DirectSum

/-! # Entropy of a copied classical label -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem entropy_diagonal (ρ : State I) (p : Law I)
    (he : ρ.matrix = diagonal (fun i => (p i : ℂ))) : entropy ρ = shannon p := by
  rw [← neg_neg (entropy ρ), ← g_state, he, g_diagonal]
  rfl

theorem entropy_blocks (ρ : State (B × I)) (p : Law I) (σ : I → State B)
    (hρ : ρ.matrix = blockDiagonal fun i => (p i : ℂ) • (σ i).matrix) :
    entropy ρ = shannon p + ∑ i, p i * entropy (σ i) := by
  rw [entropy, State.vonNeumann_eq_shannon_add_average_of_blockDiagonal ρ p σ p.nonneg hρ,
    add_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · unfold shannon
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p i = 0
    · simp [hi, xlog2]
    · rw [xlog2, ite_eq_right hi, log2, mul_assoc, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  · simp only [entropy, mul_assoc]

/-- Coherent copy of the chosen basis. -/
def copyIso (I : Type) [Fintype I] [DecidableEq I] : ReferenceIsometry I (I × I) where
  matrix := Matrix.of fun p i => if p = (i, i) then 1 else 0
  isometry := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]

theorem copy_mulVec (v : I → ℂ) (i j : I) :
    ((copyIso I).matrix *ᵥ v) (i, j) = if i = j then v i else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [copyIso, eq_comm]
  · intro k _ hk
    simp [copyIso, Ne.symm hk]
  · simp

theorem copy_lift (x : PureVector I) :
    coeff (liftKet (copyIso I) x).amp = Matrix.diagonal x.amp := by
  ext i j
  change ((copyIso I).matrix *ᵥ x.amp) (i, j) = _
  rw [copy_mulVec, Matrix.diagonal_apply]

theorem copy_signal (x : PureVector I) :
    signal (copyIso I).outputChannel x = shannon (diagProb x.state) := by
  have hh := G_scalarCombine (copyIso I) x
  rw [scalarCombine_eq, copy_lift, G_diagonal] at hh
  rw [← neg_neg (signal _ x), ← hh, shannon]
  simp_rw [diag_ket, phi]

theorem copy_apply (y : PureVector (I × B)) (i j : I) (b : B) :
    ((copyIso I).applyPureVector y).amp ((i, j), b) =
      if i = j then y.amp (i, b) else 0 := by
  exact copy_mulVec (fun i => y.amp (i, b)) i j

def extended (V : ReferenceIsometry I (B × F)) {E : Type} [Fintype E] [DecidableEq E]
    (y : PureVector (I × (D × E))) := (groupPairs (V.applyPureVector y).state).marginalA

theorem copied_blocks (y : PureVector (I × (D × F))) :
    (flip (extended (copyIso I) y)).matrix =
      Matrix.blockDiagonal fun i => (outcome y i : ℂ) • (branch y i).state.marginalA.matrix := by
  have hm (i : I) (d e : D) :
      (outcome y i : ℂ) * (branch y i).state.marginalA.matrix d e =
      ∑ f, y.amp (i, d, f) * star (y.amp (i, e, f)) := by
    rw [State.marginalA_matrix, partialTraceB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    have ht := congrArg (fun M : CMatrix (D × F) => M (d, f) (e, f)) (branch_matrix y i)
    simpa [Complex.real_smul, slice] using ht
  ext ⟨d, i⟩ ⟨e, j⟩
  simp only [flip, extended, groupPairs, State.reindex_matrix, Matrix.submatrix_apply,
    State.marginalA_matrix, partialTraceB, PureVector.state_matrix_apply, Equiv.prodComm,
    Equiv.prodProdProdComm, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, copy_apply,
    Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simpa [apply_ite (starRingEnd ℂ), ite_mul, mul_ite, State.marginalA_matrix, partialTraceB]
      using (hm i d e).symm
  · simp [apply_ite (starRingEnd ℂ), ite_mul, mul_ite, h]

theorem copy_jointEnt (y : PureVector (I × (D × F))) :
    jointEnt (copyIso I) y = shannon (outcome y) + retained y := by
  have hh := entropy_blocks _ _ _ (copied_blocks y)
  rwa [flip, entropy_reindex] at hh

end StrongAdditivity
