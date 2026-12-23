import StrongAdditivity.ModelCost
import StrongAdditivity.ProbeTrial

/-! # Cancellation by a single first-order displacement -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def direction (N W Q D : I → CMatrix A) (R : ℝ) :=
  act (adjBlocks N) Q + (-1 : ℝ) • revAct (adjBlocks W) Q +
    (-R) • (revAct (adjBlocks W) D + act (adjBlocks N) D)

def experiment (Y N W : I → CMatrix A) (p z : ℝ) : Trial I A :=
  let D := act N Y
  ⟨Y,D,direction N W (omegaBlocks Y D) D (window p),p^24,p^24,window p,z⟩

variable {u : Regulation I} {Y N W : I → CMatrix A} {r : ℝ}

omit [DecidableEq I] in
theorem cost_direction (ha : Actions u Y N W r) {C : CMatrix I}
    (hc : LinkedCost u.row u.col C) (Q : I → CMatrix A) (R : ℝ) :
    let D := act N Y
    let T := revAct W Y
    4*R*(blockCost C D).re + 2*costPair C Y (direction N W Q D R) =
      2*costPair C (D-T) Q + 2*R*costPair C (D-T) D := by
  dsimp only
  have hx (X : I → CMatrix A) : (blockCost C X).re = costPair C X X := rfl
  simp only [direction,costPair_add,costPair_smul,ha.cost_N hc,ha.cost_W hc,costPair_sub_left,hx]
  ring

theorem gain_direction (ha : Actions u Y N W r) {S : GainMap I}
    (hr : RowSupport u.row S.K) (hc : RowSupport u.col (adjBlocks S.K)) (R : ℝ) :
    let D := act N Y
    let T := revAct W Y
    let Q := omegaBlocks Y D
    2*S.model Y D T R + S.vel Y (direction N W Q D R) = hsSq (S.jump Y D T) := by
  dsimp only
  rw [ha.model_velocities hr hc R]
  simp only [direction,GainMap.vel,gainVelocity,combine_add,combine_smul,ip_add,ip_smul]
  ring

theorem test_identity (ha : Actions u Y N W r) {S : GainMap I}
    (hr : RowSupport u.row S.K) (hc : RowSupport u.col (adjBlocks S.K)) (p z : ℝ) :
    let T := experiment Y N W p z
    let D := act N Y
    let E := revAct W Y
    T.test S - z - hsSq (S.jump Y D E) =
      2 * (S.area Y D T.h T.R - S.model Y D E T.R) +
      ((S.value (stepBlocks Y T.Z T.h) - S.value Y) / T.h - S.vel Y T.Z) := by
  dsimp only
  have hm := gain_direction ha hr hc (window p)
  dsimp only at hm
  simp only [Trial.test,experiment]
  linarith only [hm]

end StrongAdditivity.IntegralProbe
