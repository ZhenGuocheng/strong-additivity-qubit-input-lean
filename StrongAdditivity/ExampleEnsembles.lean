import StrongAdditivity.RankThreeExample
import StrongAdditivity.RelativeEntropyExample
import StrongAdditivity.EntangledWitness

/-! # Separable marginals in the two examples of Section S1 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

theorem product_ensemble_separable {I A B : Type} [Fintype I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : Law I) (x : I → State A) (y : I → State B) :
    QIT.IsSeparable.{0,0,0} (w.mix (fun i => (x i).prod (y i))) :=
  QIT.IsSeparable.averageState (w.ensemble (fun i => (x i).prod (y i)))
    (fun i => QIT.IsSeparable.product (x i) (y i))

theorem copy_separable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    QIT.IsSeparable.{0,0,0} (frameState (copyIso I)) := by
  rw [← frame_ensemble]
  simp_rw [copy_column,PureVector.prod_state]
  exact product_ensemble_separable (equalLaw I) (fun i => (basisKet i).state)
    (fun i => (basisKet i).state)

theorem copied_marginals :
    let V := copyIso (Fin 2)
    let y := coherent V
    let ω := (V.applyPureVector y).state
    QIT.IsSeparable.{0,0,0} ω.marginalA ∧ QIT.IsSeparable.{0,0,0} ω.marginalB ∧
      ∀ i, outcome y i = 1/2 := by
  dsimp only
  obtain ⟨hl,hr,_⟩ := copied_example (Fin 2)
  rw [hl,hr,coherent_outcome]
  refine ⟨copy_separable _,copy_separable _,fun i => ?_⟩
  norm_num [equalLaw_apply]

theorem RankThree.separable_DF : QIT.IsSeparable.{0,0,0} RankThree.ζ.state.marginalB := by
  rw [← RankThree.product_decomposition]
  exact product_ensemble_separable (equalLaw (Tri × RankThree.Q))
    (fun i => (RankThree.pauliKet i).state) (fun i => (RankThree.pauliKet i).state)

end StrongAdditivity
