import StrongAdditivity.SampleDiagonal

/-! # The scalar comparisons for two and six blocks -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

theorem CycleData.approximation {I B E : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] {u : Regulation I}
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a : ℝ}
    (h : CycleData u K C a) (hg : u.Separated) (hc : SingleCycle u.row u.col) :
    u.Approximable K C := by
  apply u.approximable_of_samples h.regular h.herm
  intro w ho
  have he : w.Hypotheses := ⟨ho.log_laws h hg,hc⟩
  exact he.diagonal_limit h

theorem pair_approx : PairApprox := by
  intro B E _ _ _ _ V C hc a ha ha' t ht _
  exact (pair_data V hc ha ha' ht).approximation (cycle_gap twoMatch twoMatch).le pair_cycle

theorem hexagon_approx : HexagonApprox := by
  intro d a ha ha' t ht _
  exact (six_data d ha ha' ht).approximation (cycle_gap sixRow sixCol).le hex_cycle

/-- Lemma S1(i), for arbitrary rectangular blocks and all Hermitian costs. -/
theorem two_block : TwoBlockEstimate := twoBlock_of_cycle pair_approx

/-- Lemma S1(ii), for arbitrary rectangular blocks and all diagonal costs. -/
theorem six_block : SixBlockEstimate := sixBlock_of_cycle hexagon_approx

theorem two_block_matrix : MatrixTwoBlock := twoBlock_iff_matrix.mp two_block

end StrongAdditivity
