import StrongAdditivity.TrianglePhases
import StrongAdditivity.PhaseDeterminant

/-! # Optimal phases at the original matrix and at every nonnegative shift -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

theorem optimal_shift (x : PureVector Slot) {ε : ℝ} (hε : 0 ≤ ε) :
    g ((triangleState x).matrix + ε • (1 : CMatrix Tri)) ≤
      g ((triangleState (signedPartner x)).matrix + ε • (1 : CMatrix Tri)) := by
  exact ((gram_off x).shift ε).gain_psd
    (add_nonneg (triangleState _).pos.nonneg (smul_nonneg hε zero_le_one))

theorem optimal_phases : phaseMinimum := by
  intro x
  have h := (gram_off x).gain_psd (triangleState _).pos.nonneg
  rw [g_state,g_state,neg_le_neg_iff] at h
  simp only [signal,output_eq_left,← liftKet_state]
  exact h

end Six

end StrongAdditivity
