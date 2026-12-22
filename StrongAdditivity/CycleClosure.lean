import StrongAdditivity.RemoveRegulation
import StrongAdditivity.Orbits

/-! # Lemma S1 from the continuous comparison on a single cycle -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

/-- Lemma S1(i), for arbitrary rectangular blocks and all Hermitian costs. -/
theorem two_block : TwoBlockEstimate := by
  intro B E D F _ _ _ _ _ _ _ _ V y C hc
  refine IntegralProbe.rectangular (cycleReg twoMatch twoMatch) V hc pair_cycle ?_ y
  intro a ha ha' t ht _
  exact pair_data V hc ha (by linarith) ht

/-- Lemma S1(ii), for arbitrary rectangular blocks and all diagonal costs. -/
theorem six_block : SixBlockEstimate := by
  intro D F _ _ _ _ y d
  refine IntegralProbe.rectangular (cycleReg sixRow sixCol) sixIso (diagC_herm d) hex_cycle ?_ y
  intro a ha ha' t ht _
  exact six_data d ha (by linarith) ht

theorem two_block_matrix : MatrixTwoBlock := twoBlock_iff_matrix.mp two_block

end StrongAdditivity
