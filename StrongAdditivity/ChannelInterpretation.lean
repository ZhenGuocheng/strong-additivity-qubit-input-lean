import StrongAdditivity.InputBlocks
import StrongAdditivity.MainResults

/-! # The qubit-input entropy bound with the measured average on the reference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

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

theorem rank_one_input_product (τ : State (A × D)) (hr : τ.marginalA.matrix.rank ≤ 1) :
    τ = τ.marginalA.prod τ.marginalB := by
  have he := inputPair_purification τ
  have hy : (inputPurification τ).state.marginalA.matrix.rank ≤ 1 := by
    rw [purification_left]
    exact hr
  obtain ⟨a,u,h⟩ := factor_rank_one _ hy
  rw [h] at he
  have hp : inputPair (a.prod u) = a.state.prod u.state.marginalA := by
    apply State.ext
    ext ⟨i,d⟩ ⟨j,e⟩
    rw [inputPair_entry]
    change _ = a.state.matrix i j * u.state.marginalA.matrix d e
    rw [State.marginalA_matrix,partialTraceB,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [PureVector.prod_amp,PureVector.state_matrix_apply,star_mul']
    ring
  rw [hp] at he
  have ha := congrArg State.marginalA he
  have hb := congrArg State.marginalB he
  rw [prod_left] at ha
  rw [prod_right] at hb
  rw [← ha,← hb]
  exact he.symm

/-- With a rank-one marginal the channel estimate is an equality, even for
a basis in which an outcome has probability zero. -/
theorem rank_one_input_exact (V : ReferenceIsometry A (B × E)) (τ : State (A × D))
    (hr : τ.marginalA.matrix.rank ≤ 1) :
    EF (liftState V τ.marginalA) + blockMean τ =
      entropy ((V.outputChannel.prod (Channel.idChannel D)).applyState τ) := by
  have hy : (inputPurification τ).state.marginalA.matrix.rank ≤ 1 := by
    rw [purification_left]
    exact hr
  have hh := pure_rank_one_equality (V.applyPureVector (inputPurification τ))
    (by rw [apply_left,rank_lift]; exact hy)
  rw [apply_left,apply_right,purification_left,← rank_one_retained_exact _ hy,retained_input] at hh
  exact hh.trans (purified_output V τ)

/-- In the second term each nonzero diagonal block is normalized by its trace. -/
theorem qubit_input_reference (V : ReferenceIsometry (Fin 2) (B × E))
    (τ : State (Fin 2 × D)) :
    EF (liftState V τ.marginalA) + blockMean τ ≤
      entropy ((V.outputChannel.prod (Channel.idChannel D)).applyState τ) := by
  have ht : τ.marginalA.matrix.rank ≤ 2 :=
    τ.marginalA.matrix.rank_le_card_width.trans (Fintype.card_fin 2).le
  rcases ht.eq_or_lt with h | h
  · have hh := retained_two V (inputPurification τ) (by
      rw [apply_left,rank_lift,purification_left,h])
    rwa [apply_left,purification_left,retained_input,purified_output] at hh
  · exact (rank_one_input_exact V τ (Nat.le_of_lt_succ h)).le

/-- Channel-only formulation with the output entropy roof. -/
theorem qubit_reference_roof (Φ : Channel (Fin 2) B) (τ : State (Fin 2 × D)) :
    outputRoof Φ τ.marginalA + blockMean τ ≤
      entropy ((Φ.prod (Channel.idChannel D)).applyState τ) := by
  have hh := qubit_input_reference Φ.krausStinespring τ
  rwa [← msw_roof,Channel.krausStinespring_outputChannel] at hh

/-- Replacing the roof by the minimum output entropy gives the order-one
bound for arbitrary output and reference dimensions. -/
theorem qubit_reference_minimum (Φ : Channel (Fin 2) B) (τ : State (Fin 2 × D)) :
    Smin Φ + blockMean τ ≤ entropy ((Φ.prod (Channel.idChannel D)).applyState τ) :=
  (add_le_add_left (Smin_le_roof Φ _) _).trans (qubit_reference_roof Φ τ)

end StrongAdditivity
