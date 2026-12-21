import StrongAdditivity.MaskedError
import StrongAdditivity.ScaleExponential
import StrongAdditivity.Intertwiner

/-! # A polynomially bounded representative of the logarithmic derivative -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y : SeqMat A}

def seqLogL (X : SeqMat A) : SeqMat A := fun j => logLeft (X j)
def seqLogR (X : SeqMat A) : SeqMat A := fun j => logRight (X j)
def omegaSeq (Y X Z : SeqMat A) : SeqMat A := fun j => mixedLog (Y j) (X j) (Z j)

theorem omegaSeq_left (Y X L : SeqMat A) :
    omegaSeq Y X (L * X) = (seqLogL Y * L - L * seqLogL X) * X :=
  funext fun _ => mixedLog_left _ _ _

theorem omegaSeq_right (Y X R : SeqMat A) :
    omegaSeq Y X (Y * R) = Y * (seqLogR Y * R - R * seqLogR X) :=
  funext fun _ => mixedLog_right _ _ _

namespace Wire

def Derivative (f g : Wire s X Y) : Prop := s.Near (g.L * X) (omegaSeq Y X (f.L * X))

variable {f g : Wire s X Y}

theorem Derivative.left (h : f.Derivative g) :
    s.Near (g.L * X) ((seqLogL Y * f.L - f.L * seqLogL X) * X) := by
  rwa [Derivative,omegaSeq_left] at h

theorem Derivative.right (h : f.Derivative g) :
    s.Near (Y * g.R) (Y * (seqLogR Y * f.R - f.R * seqLogR X)) := by
  rwa [Derivative,g.map,f.map,omegaSeq_right] at h

def truncate (f : Wire s X Y) (F : ∀ j, SquareFrame (Y j)) (G : ∀ j, SquareFrame (X j)) :
    Wire s X Y where
  L j := (F j).cutL (G j) (s.x j)⁻¹ (f.L j)
  R j := (F j).cutR (G j) (s.x j)⁻¹ (f.R j)
  left := by
    apply (((DecayScale.Moderate.const s 9).mul (.inv_scale s)).mul f.left).of_bound
    exact Eventually.of_forall fun j => (abs_of_nonneg (norm_nonneg _)).trans_le
      ((F j).cutL_norm (G j) _ (inv_pos.mpr (s.pos j)) _)
  right := by
    apply (((DecayScale.Moderate.const s 9).mul (.inv_scale s)).mul f.right).of_bound
    exact Eventually.of_forall fun j => (abs_of_nonneg (norm_nonneg _)).trans_le
      ((F j).cutR_norm (G j) _ (inv_pos.mpr (s.pos j)) _)
  map := funext fun j => (F j).cut_map (G j) _ (congrFun f.map j)

theorem derivative_truncate (f : Wire s X Y) (F : ∀ j, SquareFrame (Y j))
    (G : ∀ j, SquareFrame (X j)) (hx : s.Moderate fun j => HS (X j))
    (hy : s.Moderate fun j => HS (Y j)) : f.Derivative (f.truncate F G) := by
  let r := fun j => 1 + ‖f.L j‖ + ‖f.R j‖
  have hr : s.Moderate r :=
    ((DecayScale.Moderate.const s 1).add f.left).add f.right
  have hx' : s.Moderate (fun j => hsSq (X j)) := by simpa only [HS_sq] using hx.pow 2
  have hy' : s.Moderate (fun j => hsSq (Y j)) := by simpa only [HS_sq] using hy.pow 2
  have ht := (DecayScale.Moderate.const s 8).mul_fast s.exp_fast
  apply DecayScale.Fast.of_sq
  apply (ht.mul_mod (((hr.pow 2).mul hy').add ((hr.pow 2).mul hx'))).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sq_nonneg _),HS_sq]
  exact (F j).cut_error (G j) (inv_pos.mpr (s.pos j)) (congrFun f.map j)
    (show 0 < r j by unfold r; positivity)
    (by unfold r; linarith [norm_nonneg (f.R j)])
    (by unfold r; linarith [norm_nonneg (f.L j)])

end Wire
end StrongAdditivity
