import StrongAdditivity.Flags
import StrongAdditivity.Discard
import QIT.States.MaximallyEntangled

/-! # Normalized projections and their equal-weight purifications -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder

variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

def columnKet (V : ReferenceIsometry I A) (i : I) := liftKet V (basisKet i)

theorem column_amp (V : ReferenceIsometry I A) (i : I) (a : A) :
    (columnKet V i).amp a = V.matrix a i := by
  change (V.matrix *ᵥ Pi.single i 1) a = _
  rw [Matrix.mulVec_single_one]
  rfl

variable [Nonempty I]

def equalLaw (I : Type) [Fintype I] [Nonempty I] : Law I :=
  ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity, by
    have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul,h]⟩

omit [DecidableEq I] in
@[simp] theorem equalLaw_apply (i : I) : equalLaw I i = (Fintype.card I : ℝ)⁻¹ := rfl

omit [DecidableEq I] in
theorem equalLaw_positive (i : I) : 0 < equalLaw I i := by
  rw [equalLaw_apply]
  positivity

omit [DecidableEq I] in
theorem equalLaw_entropy : shannon (equalLaw I) = Real.log (Fintype.card I) := by
  unfold shannon
  change -(∑ i, equalLaw I i * Real.log ((Fintype.card I : ℝ)⁻¹)) = _
  rw [Law.mean_const,Real.log_inv,neg_neg]

theorem mixed_rank : (State.maximallyMixed I).matrix.rank = Fintype.card I :=
  Matrix.rank_of_isUnit _ State.maximallyMixed_posDef.isUnit

theorem mixed_support : supp (State.maximallyMixed I) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_dim,Module.finrank_pi,mixed_rank]

theorem mixed_diagonal : diagProb (State.maximallyMixed I) = equalLaw I := by
  apply Subtype.ext
  funext i
  change ((State.maximallyMixed I).matrix i i).re = (Fintype.card I : ℝ)⁻¹
  simp

theorem mixed_entropy : entropy (State.maximallyMixed I) = Real.log (Fintype.card I) := by
  rw [← equalLaw_entropy]
  apply entropy_diagonal
  ext i j
  simp [Matrix.diagonal_apply,Matrix.one_apply,mul_ite]

/-- The normalized projector onto the subspace spanned by the columns of V. -/
def frameState (V : ReferenceIsometry I A) := liftState V (State.maximallyMixed I)

theorem frame_matrix (V : ReferenceIsometry I A) :
    (frameState V).matrix = ((Fintype.card I : ℂ)⁻¹) • (V.matrix * V.matrixᴴ) := by
  rw [frameState,lift_matrix,State.maximallyMixed_matrix,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem frame_rank (V : ReferenceIsometry I A) : (frameState V).matrix.rank = Fintype.card I :=
  (rank_lift V _).trans mixed_rank

theorem frame_support (V : ReferenceIsometry I A) : supp (frameState V) = imageSpace V ⊤ := by
  rw [frameState,supp_lift,mixed_support]

/-- The label comes first, followed by the chosen column. -/
def coherent (V : ReferenceIsometry I A) : PureVector (I × A) :=
  (V.applyPureVector (PureVector.maximallyEntangled (Equiv.refl I))).reindex (Equiv.prodComm A I)

theorem coherent_left (V : ReferenceIsometry I A) :
    (coherent V).state.marginalA = State.maximallyMixed I := by
  rw [coherent,PureVector.reindex_state]
  change (flip _).marginalA = _
  rw [flip_left,apply_right]
  exact PureVector.maximallyEntangled_marginalB _

theorem coherent_right (V : ReferenceIsometry I A) :
    (coherent V).state.marginalB = frameState V := by
  rw [coherent,PureVector.reindex_state]
  change (flip _).marginalB = _
  rw [flip_right,apply_left]
  exact congrArg (liftState V) (PureVector.maximallyEntangled_marginalA _)

theorem frame_entropy (V : ReferenceIsometry I A) : entropy (frameState V) = Real.log (Fintype.card I) := by
  rw [← coherent_right, ← entropy_complement,coherent_left,mixed_entropy]

theorem coherent_outcome (V : ReferenceIsometry I A) : outcome (coherent V) = equalLaw I := by
  rw [← diag_eq_outcome,coherent_left,mixed_diagonal]

theorem coherent_amp (V : ReferenceIsometry I A) (i : I) (a : A) :
    (coherent V).amp (i,a) = V.matrix a i * (Real.sqrt (Fintype.card I : ℝ) : ℂ)⁻¹ := by
  simp [coherent,PureVector.reindex_amp,ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp,Matrix.mulVec,dotProduct,PureVector.maximallyEntangled_amp]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem coherent_branch (V : ReferenceIsometry I A) (i : I) :
    (branch (coherent V) i).state = (columnKet V i).state := by
  apply State.ext
  apply smul_right_injective (CMatrix A) (equalLaw_positive i).ne'
  have h := branch_matrix (coherent V) i
  rw [coherent_outcome] at h
  dsimp only
  rw [h]
  ext a b
  simp only [rankOneMatrix,slice,coherent_amp,Matrix.vecMulVec_apply,Matrix.smul_apply,
    PureVector.state_matrix_apply,column_amp,equalLaw_apply,Complex.real_smul,
    star_mul',star_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_inv]
  have hs : (Real.sqrt (Fintype.card I : ℝ) : ℂ)^2 = ((Fintype.card I : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  rw [← hs,← inv_pow]
  ring

theorem frame_ensemble (V : ReferenceIsometry I A) :
    (equalLaw I).mix (fun i => (columnKet V i).state) = frameState V := by
  have h := branch_ensemble (coherent V)
  simp_rw [coherent_branch,coherent_outcome,coherent_right] at h
  exact h

theorem coherent_retained (V : ReferenceIsometry I (A × B)) :
    retained (coherent V) = ∑ i, equalLaw I i * ent (columnKet V i) := by
  simp only [retained,coherent_outcome,coherent_branch,ent]

end StrongAdditivity
