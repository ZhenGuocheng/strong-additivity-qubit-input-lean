import StrongAdditivity.FrequencyTransfer
import StrongAdditivity.ColumnTransport

/-! # Transport of an action between left and right coordinates -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y L M N H R : SeqMat A}

def rightAct (X M : SeqMat A) := seqAdj (polarSeq X) * M * polarSeq X

theorem right_poly (X : SeqMat A) (hm : s.Poly M) : s.Poly (rightAct X M) :=
  (((polar_unit X).adj.poly s).mul hm).mul ((polar_unit X).poly s)

theorem right_map (M X : SeqMat A) :
    rightAct X M * rootSeq (seqAdj X) = seqAdj (polarSeq X) * (M * X) := by
  rw [rightAct,mul_assoc,polar_right_seq,mul_assoc]

theorem right_action (P : Wire s X X) :
    rightAct X P.L * rootSeq (seqAdj X) = rootSeq (seqAdj X) * P.R := by
  rw [right_map,P.map,← mul_assoc,polar_cancel]

theorem left_action (P : Wire s X X) :
    P.L * rootSeq X = rootSeq X * (polarSeq X * P.R * seqAdj (polarSeq X)) := by
  rw [← mul_assoc,← mul_assoc,polar_left,← P.map,mul_assoc]
  have he : X * seqAdj (polarSeq X) = rootSeq X := by
    conv_lhs => lhs; rw [← polar_left X]
    rw [mul_assoc,(polar_unit X).right,mul_one]
  rw [he]

theorem coord_iff (T : SeqMat A) :
    s.Near (T * rightAct X M * rootSeq (seqAdj X)) (rightAct Y N * T * rootSeq (seqAdj X)) ↔
    s.Near (polarSeq Y * T * seqAdj (polarSeq X) * M * X)
      (N * (polarSeq Y * T * seqAdj (polarSeq X)) * X) := by
  have hu := polar_unit Y
  constructor
  · intro h
    have he := h.left (hu.poly s)
    simp only [rightAct,← mul_assoc,hu.right,one_mul] at he
    simpa only [mul_assoc,polar_right_seq,polar_cancel] using he
  · intro h
    have he := h.left (hu.adj.poly s)
    simp only [← mul_assoc,hu.left,one_mul] at he
    simpa only [rightAct,mul_assoc,polar_right_seq,polar_cancel] using he

theorem move_comm (hm : s.Poly M) (hr : s.Poly R)
    (he : M * H = H * R) (hs : s.Near (H * L) (L * H)) (hc : s.Near (H*(L*R)) (H*(R*L))) :
    s.Near (L*M*H) (M*L*H) := by
  rw [mul_assoc,he,← mul_assoc]
  refine (hs.symm.right hr).trans ?_
  rw [mul_assoc]
  refine hc.trans ?_
  rw [← mul_assoc,← he,mul_assoc,mul_assoc]
  exact hs.left hm

end StrongAdditivity.Frequency
