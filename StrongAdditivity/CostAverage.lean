import StrongAdditivity.CostRelabel

/-! # Positive matrix decompositions with subnormalized entries -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {I : Type} [Fintype I]

theorem normalize (ρ : State A) {M : CMatrix A} (h : M.PosSemidef) :
    ∃ X : State A, M.trace.re • X.matrix = M := by
  by_cases hm : M = 0
  · exact ⟨ρ,by simp [hm]⟩
  have hp := State.posSemidef_trace_ne_zero_of_ne_zero h hm
  exact ⟨State.normalizePSD M h hp,by rw [State.normalizePSD_matrix,smul_inv_smul₀ hp]⟩

theorem trace_sum_one (ρ : State A) (X : I → State A) (p : I → ℝ)
    (h : ∑ i, p i • (X i).matrix = ρ.matrix) : ∑ i, p i = 1 := by
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_sum,trace_smul,State.trace_eq_one,Complex.real_smul,
    mul_one,← Complex.ofReal_sum] at ht
  exact_mod_cast ht

theorem concave (ρ : State A) (X : I → State A) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i • (X i).matrix = ρ.matrix) :
    ∑ i, p i * entropy (X i) ≤ entropy ρ := by
  let w : Law I := ⟨p,hp,trace_sum_one ρ X p h⟩
  have he : w.mix X = ρ := State.ext h
  exact (entropy_concave w X).trans_eq (congrArg entropy he)

theorem convex_group (ω : State ((A × B) × (A × B)))
    (X : I → State ((A × B) × (A × B))) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i • (X i).matrix = ω.matrix) :
    EF (groupPairs ω) ≤ ∑ i, p i *
      (entropy (X i).marginalA.marginalA + entropy (X i).marginalB.marginalA) := by
  let w : Law I := ⟨p,hp,trace_sum_one ω X p h⟩
  have he : w.mix X = ω := State.ext h
  rw [← he,group_mix]
  apply (EF_convex _ _).trans
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
  apply (EF_le_left _).trans
  have hh := entropy_subadditive (groupPairs (X i)).marginalA
  rwa [group_left_left,group_left_right] at hh

end MarginalCost

end StrongAdditivity
