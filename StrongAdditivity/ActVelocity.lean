import StrongAdditivity.LabelAction
import StrongAdditivity.CenterGain

/-! # Pairing logarithmic differences with the gradient -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E A F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]

theorem gamma_logRight (V : Matrix A F ℂ) : gamma V = V * logRight V :=
  gram_intertwines V Real.log

theorem gamma_adj (V : Matrix A F ℂ) : gamma Vᴴ = (gamma V)ᴴ := by
  rw [gamma_logRight,logRight,conjTranspose_conjTranspose,gamma,conjTranspose_mul]
  exact congrArg (Vᴴ * ·) (logLeft_herm V).eq.symm

omit [DecidableEq A] [DecidableEq F] in
theorem ip_adj (V Z : Matrix A F ℂ) : ip Vᴴ Zᴴ = ip V Z := by
  rw [ip,hsInner_adj,← ip,ip_comm]

namespace GainMap
variable (S : GainMap I) (Y Z : I → Matrix A F ℂ)

theorem vel_adj : S.adj.vel (adjBlocks Y) (adjBlocks Z) = S.vel Y Z := by
  have he : defect (adjBlocks S.K) (adjBlocks Y) = (defect S.K Y)ᴴ := by
    rw [defect,defect,combine_adj,gamma_adj,conjTranspose_sub,
      ← combine_adj S.K (fun i => gamma (Y i))]
    congr 1
    apply congrArg (combine (adjBlocks S.K))
    funext i
    exact gamma_adj _
  change 2 * ip (defect (adjBlocks S.K) _) (combine (adjBlocks S.K) _) = 2 * ip _ _
  rw [he,combine_adj]
  exact congrArg (fun t : ℝ => 2 * t) (ip_adj (defect S.K Y) (combine S.K Z))

variable {S} {N : I → CMatrix A} {M : S.B → CMatrix A}

theorem rightLog_act (h : Respects S.K N M) :
    S.rightLog Y (act N Y) = labelOp M * defect S.K Y := by
  have he : (fun i => act N Y i * logRight (Y i)) = act N (fun i => gamma (Y i)) := by
    funext i
    rw [act,act,Matrix.mul_assoc,gamma_logRight]
  rw [rightLog,he,h.combine_act,h.combine_act,Matrix.mul_assoc,
    ← gamma_logRight,defect,Matrix.mul_sub]

theorem right_velocity (h : Respects S.K N M) :
    2 * ip (combine S.K Z) (S.rightLog Y (act N Y)) = S.vel Y (act (adjBlocks N) Z) := by
  rw [rightLog_act Y h,ip_comm,ip_left,← h.combine_adjAct]
  rfl

theorem left_velocity {W : I → CMatrix F} {T : S.E → CMatrix F}
    (h : Respects (adjBlocks S.K) W T) :
    2 * ip (combine S.K Z) (S.leftLog Y (revAct W Y)) = S.vel Y (revAct (adjBlocks W) Z) := by
  have he := right_velocity (S := S.adj) (adjBlocks Y) (adjBlocks Z) (N := W) (M := T) h
  rw [← adj_revAct,← adj_revAct,S.vel_adj] at he
  rw [← he]
  have hl : S.adj.rightLog (adjBlocks Y) (adjBlocks (revAct W Y)) =
      (S.leftLog Y (revAct W Y))ᴴ := by
    have hu := S.adj.adj_leftLog (adjBlocks Y) (adjBlocks (revAct W Y))
    rw [adjBlocks_adj,adjBlocks_adj] at hu
    have hv : S.leftLog Y (revAct W Y) =
        (S.adj.rightLog (adjBlocks Y) (adjBlocks (revAct W Y)))ᴴ := by
      unfold leftLog at hu ⊢
      dsimp only [adj] at hu
      rw [adjBlocks_adj] at hu
      exact hu
    rw [hv]
    exact (conjTranspose_conjTranspose _).symm
  rw [hl]
  change _ = 2 * ip (combine (adjBlocks S.K) (adjBlocks Z)) _
  rw [combine_adj]
  exact congrArg (fun t : ℝ => 2 * t)
    (ip_adj (combine S.K Z) (S.leftLog Y (revAct W Y))).symm

end GainMap
end StrongAdditivity
