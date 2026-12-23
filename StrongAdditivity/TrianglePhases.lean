import StrongAdditivity.EntryComparison
import StrongAdditivity.CyclicDeterminant

/-! # The unique common column and prescribed moduli of the Gram entries -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

theorem common_column (i j : Tri) (h : i ≠ j) :
    ∃ k : Tri, ∀ l : Tri, l ≠ k → i = l ∨ j = l := by
  have ha : ∀ i j : Tri, i ≠ j → ∃ k : Tri, ∀ l : Tri, l ≠ k → i = l ∨ j = l := by decide
  exact ha i j h

theorem gram_off (x : PureVector Slot) :
    OffDiagonal (triangleState (signedPartner x)).matrix (triangleState x).matrix := by
  refine ⟨(triangleState _).pos.isHermitian,(triangleState _).pos.isHermitian,triangle_diag x,?_⟩
  intro i j hij
  obtain ⟨k,hk⟩ := common_column i j hij
  have he (y : PureVector Slot) :
      (triangleState y).matrix i j = (liftKet sixIso y).amp (i,k) *
        star ((liftKet sixIso y).amp (j,k)) := by
    simp only [triangleState,State.marginalA_matrix,partialTraceB,PureVector.state_matrix_apply]
    refine Finset.sum_eq_single k ?_ (by simp)
    intro l _ hl
    rcases hk l hl with hi|hj
    · rw [hi,six_zero,zero_mul]
    · rw [hj,six_zero,star_zero,mul_zero]
  rw [he,he,triangle_product x hij]

end Six

end StrongAdditivity
