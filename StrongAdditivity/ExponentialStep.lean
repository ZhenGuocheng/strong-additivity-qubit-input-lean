import StrongAdditivity.BlendEstimate
import StrongAdditivity.ExpCommute
import StrongAdditivity.RootWeight
import StrongAdditivity.WireDerivative

/-! # Transport of a square root by a polynomially bounded exponential -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y L M : SeqMat A}

def expStep (L : SeqMat A) : SeqMat A := fun j => scaledExp (L j) 1

theorem expStep_adj (L : SeqMat A) : seqAdj (expStep L) = expStep L :=
  funext fun j => (scaledExp_herm (L j) 1).eq

structure LogBound (s : DecayScale) (L : SeqMat A) : Prop where
  self : seqAdj L = L
  bound : ∀ j, ‖L j‖ ≤ -Real.log (s.x j)

namespace LogBound
variable (h : LogBound s L)
include h

theorem poly : s.Poly L := by
  apply (DecayScale.Moderate.inv_scale s).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (s.pos j))
  rw [Real.log_inv] at he
  linarith [h.bound j]

theorem exp : s.Poly (expStep L) := by
  apply (DecayScale.Moderate.inv_scale s).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact scaledExp_bound (L := L j) (congrFun h.self j) (s.pos j) (s.small j)
    (h.bound j) ⟨zero_le_one,le_rfl⟩

theorem comm (he : s.Near (L * M) (M * L)) :
    s.Near (expStep L * M) (M * expStep L) := by
  apply ((DecayScale.Moderate.inv_scale s).mul_fast he).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _)]
  exact exp_comm_bound (L := L j) (congrFun h.self j) (s.pos j) (h.bound j) (M j)

end LogBound

structure LogLink (s : DecayScale) (X Y L : SeqMat A) : Prop where
  diff : L = seqLogL X - seqLogL Y
  source : ∀ j, (X j * (X j)ᴴ).PosDef
  target : ∀ j, (Y j * (Y j)ᴴ).PosDef
  lower : ∀ j, s.x j • (X j * (X j)ᴴ) ≤ Y j * (Y j)ᴴ
  upper : ∀ j, s.x j • (Y j * (Y j)ᴴ) ≤ X j * (X j)ᴴ
  smooth : s.Near (rootSeq X * L) (L * rootSeq X)

namespace LogLink
variable (h : LogLink s X Y L)
include h

theorem log_bound : LogBound s L := by
  constructor
  · rw [h.diff,seqAdj_sub]
    funext j
    exact congrArg₂ (· - ·) (logLeft_herm (X j)).eq (logLeft_herm (Y j)).eq
  · intro j
    rw [h.diff]
    exact log_size (s.pos j) (s.small j) (h.source j) (h.target j) (h.lower j) (h.upper j)

theorem step : s.Near (rootSeq X) (expStep L * rootSeq Y) := by
  have hi := DecayScale.Moderate.inv_scale s
  apply ((DecayScale.Moderate.const s (1/2)).mul_fast
    (hi.mul_fast (hi.sqrt.mul_fast h.smooth))).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _),h.diff]
  exact root_exponential (h.source j) (h.target j) (s.pos j) (s.small j) (h.lower j) (h.upper j)

theorem step_adj : s.Near (rootSeq X) (rootSeq Y * expStep L) := by
  simpa only [seqAdj_mul,expStep_adj,rootSeq_adj] using h.step.adj

end LogLink
end StrongAdditivity
