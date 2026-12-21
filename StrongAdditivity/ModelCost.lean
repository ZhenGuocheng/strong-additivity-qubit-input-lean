import StrongAdditivity.ActionCost
import StrongAdditivity.ComparisonErrors

/-! # Exact cancellation of the quadratic cost in the common-direction model -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {u : Regulation I} {Y N W D T Z : I → CMatrix A} {a r c : ℝ} {S : GainMap I}

theorem Actions.model_velocities (h : Actions u Y N W r)
    (hr : RowSupport u.row S.K) (hc : RowSupport u.col (adjBlocks S.K)) (R : ℝ) :
    let D := act N Y
    let T := revAct W Y
    let Q := omegaBlocks Y D
    2 * S.model Y D T R =
      hsSq (S.jump Y D T) +
      (S.vel Y (revAct (adjBlocks W) Q) - S.vel Y (act (adjBlocks N) Q)) +
      R * (S.vel Y (revAct (adjBlocks W) D) + S.vel Y (act (adjBlocks N) D)) := by
  obtain ⟨M,hm,_⟩ := hr.lift h.pos.le h.row h.normN
  obtain ⟨U,hu,_⟩ := hc.lift h.pos.le h.col h.normW
  dsimp only
  rw [← S.left_velocity Y _ hu,← S.left_velocity Y _ hu,
      ← S.right_velocity Y _ hm,← S.right_velocity Y _ hm]
  simp only [GainMap.model,GainMap.jump,ip_sub]
  ring

omit [DecidableEq A] [DecidableEq I] in
theorem costPair_sub_left (C : CMatrix I) (X Y Z : I → CMatrix A) :
    costPair C (X-Y) Z = costPair C X Z - costPair C Y Z := by
  simp only [costPair,Pi.sub_apply,hsInner,conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub,
    mul_sub,Finset.sum_sub_distrib,Complex.sub_re]

namespace Regulation

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {C : CMatrix I}

theorem model_sum (h : CycleData u K C a) (hv : Actions u Y N W r) (k : ℕ) (R : ℝ) :
    let D := act N Y
    let T := revAct W Y
    let Q := omegaBlocks Y D
    let hk := h.regular.orthogonal
    2 * u.sumGain hk k (fun S => S.model Y D T R) =
      u.sumGain hk k (fun S => hsSq (S.jump Y D T)) +
      (u.sumGain hk k (fun S => S.vel Y (revAct (adjBlocks W) Q)) -
       u.sumGain hk k (fun S => S.vel Y (act (adjBlocks N) Q))) +
      R * (u.sumGain hk k (fun S => S.vel Y (revAct (adjBlocks W) D)) +
       u.sumGain hk k (fun S => S.vel Y (act (adjBlocks N) D))) := by
  dsimp only
  rw [← sumGain_mul,← sumGain_sub,← sumGain_add,← sumGain_add,← sumGain_mul,← sumGain_add]
  unfold sumGain
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs := h.component l
  exact congrArg (u.coeffWeight l * ·)
    (hv.model_velocities (S := u.component h.regular.orthogonal l) hs.1 hs.2.1 R)

theorem model_cost (h : CycleData u K C a) (hv : Actions u Y N W r) (k : ℕ) (R : ℝ) :
    let D := act N Y
    let T := revAct W Y
    let Q := omegaBlocks Y D
    let hk := h.regular.orthogonal
    let C' := u.shifted C (u.optimum K C) k
    2 * u.sumGain hk k (fun S => S.model Y D T R) -
      u.sumGain hk k (fun S => hsSq (S.jump Y D T)) - 4*R * (blockCost C' D).re =
        (u.first hk C k Y (revAct (adjBlocks W) Q) - u.first hk C k Y (act (adjBlocks N) Q)) +
        R * (u.first hk C k Y (revAct (adjBlocks W) D) + u.first hk C k Y (act (adjBlocks N) D)) +
        2 * costPair C' (T-D) Q + 2*R * costPair C' (T-D) D := by
  have he := h.linked.shifted k (u.optimum K C)
  have hm := model_sum h hv k R
  dsimp only at hm ⊢
  rw [hm]
  simp only [first,hv.cost_W he,hv.cost_N he,costPair_sub_left]
  have hx (X : I → CMatrix A) (A' : CMatrix I) : (blockCost A' X).re = costPair A' X X := rfl
  rw [hx]
  ring

end Regulation
end StrongAdditivity
