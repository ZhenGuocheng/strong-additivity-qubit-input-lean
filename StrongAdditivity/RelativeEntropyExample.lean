import StrongAdditivity.UniformFrame
import StrongAdditivity.RankOne

/-! # A sharp relative-entropy correction for a copied label

The two labels of the example following the KL bound can be replaced
by any nonempty finite label set. The calculation uses no rank hypothesis.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem copy_column (i : I) :
    columnKet (copyIso I) i = (basisKet i).prod (basisKet i) := by
  apply ket_ext
  funext p
  rcases p with ⟨j,k⟩
  rw [column_amp]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [copyIso,basisKet,hj,hk,Ne.symm]

theorem copy_frame_EF : EF (frameState (copyIso I)) = 0 := by
  rw [← frame_ensemble]
  simp_rw [copy_column,PureVector.prod_state]
  exact EF_separable _ _ _

theorem copy_retained : retained (coherent (copyIso I)) = 0 := by
  rw [coherent_retained]
  simp only [copy_column,ent,PureVector.prod_state,prod_left,entropy_pure,mul_zero,
    Finset.sum_const_zero]

omit [DecidableEq I] in
theorem uniform_divergence (q : Law I) :
    divergence q (equalLaw I) = Real.log (Fintype.card I) - shannon q := by
  rw [divergence_identity q _ equalLaw_positive]
  change -shannon q - (∑ i, q i * Real.log ((Fintype.card I : ℝ)⁻¹)) = _
  rw [Law.mean_const, Real.log_inv]
  ring

theorem copy_penalized (x : PureVector I) :
    penalized (copyIso I).outputChannel (equalLaw I) x = Real.log (Fintype.card I) := by
  rw [penalized,copy_signal,uniform_divergence]
  ring

theorem copy_kl (ρ : State I) :
    klRoof (copyIso I).outputChannel (equalLaw I) ρ = Real.log (Fintype.card I) := by
  obtain ⟨J, inst, w, x, _, _, he⟩ := roof_attained
    (penalized_continuous (copyIso I).outputChannel equalLaw_positive) ρ
  simp_rw [copy_penalized,Law.mean_const] at he
  exact he.symm

/-- The two marginals are mixtures of diagonal product vectors. The KL
term accounts for the entire entropy across the regrouped partition. -/
theorem copied_example (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    let V := copyIso I
    let y := coherent V
    let ω := (V.applyPureVector y).state
    ω.marginalA = frameState V ∧ ω.marginalB = frameState V ∧
    EF ω.marginalA = 0 ∧ EF ω.marginalB = 0 ∧ retained y = 0 ∧
    klRoof V.outputChannel (outcome y) y.state.marginalA = Real.log (Fintype.card I) ∧
    jointEnt V y = Real.log (Fintype.card I) := by
  dsimp only
  rw [apply_left,apply_right,coherent_left,coherent_right,copy_jointEnt,
    coherent_outcome,copy_retained,add_zero,equalLaw_entropy,copy_kl]
  exact ⟨rfl,rfl,copy_frame_EF,copy_frame_EF,rfl,rfl,rfl⟩

/-- The matrices Kᵢ and Yᵢ are respectively Eᵢᵢ and Eᵢᵢ / √2. -/
theorem two_label_matrices (i : Fin 2) :
    coeff (columnKet (copyIso (Fin 2)) i).amp = Matrix.single i i 1 ∧
    coeff (slice (coherent (copyIso (Fin 2))) i) =
      (Real.sqrt 2 : ℂ)⁻¹ • Matrix.single i i 1 := by
  constructor
  · ext j k
    simp [coeff,column_amp,copyIso,Matrix.single_apply,eq_comm]
  · ext j k
    simp [coeff,slice,coherent_amp,copyIso,Matrix.single_apply,eq_comm,ite_mul,mul_ite]

theorem log_two_gain :
    let V := copyIso (Fin 2)
    let y := coherent V
    let ω := (V.applyPureVector y).state
    EF ω.marginalA + retained y = 0 ∧ EF ω.marginalB = 0 ∧
    klRoof V.outputChannel (outcome y) y.state.marginalA = Real.log 2 ∧
    jointEnt V y = Real.log 2 := by
  obtain ⟨_,_,ha,hb,hr,hk,hj⟩ := copied_example (Fin 2)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at hk hj
  exact ⟨by rw [ha,hr,add_zero],hb,hk,hj⟩

end StrongAdditivity
