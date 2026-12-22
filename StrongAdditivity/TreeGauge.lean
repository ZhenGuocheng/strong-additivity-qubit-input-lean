import StrongAdditivity.TreeFrame
import StrongAdditivity.SequenceConjugation

/-! # One row and one column basis change for each vertex of the bipartite graph -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}

namespace TreeFrame
variable (T : w.TreeFrame v)

theorem unit (i : I) : UnitarySeq (T.L i) := by
  obtain ⟨_,_,hp⟩ := T.path i
  exact hp.unit

def H (i : I) := seqConj (seqAdj (T.L i)) (rootSeq (w.block i))

def flowAt (i : I) (τ : ℕ → ℝ) := seqConj (seqAdj (T.L i)) (powers (w.block i) τ)

theorem at_base : T.H v = rootSeq (w.block v) := by
  rw [H,T.base,show seqAdj (1 : SeqMat w.Sizes) = 1 from funext fun _ => Matrix.conjTranspose_one,
    seqConj_one]

def U := w.connector .col v (u.col.mate v) * T.L (u.col.mate v)

theorem closing_path : ∃ n, w.FrequencyPath v v n T.U := by
  obtain ⟨_,_,hp⟩ := T.path (u.col.mate v)
  exact ⟨_,hp.col_extension (u.col.flip _)⟩

theorem U_unit : UnitarySeq T.U := by
  obtain ⟨_,hp⟩ := T.closing_path
  exact hp.unit

variable [DecidableEq I]

def R (i : I) :=
  if i = v then w.rightFrom (u.col.mate v) (T.L (u.col.mate v))
  else w.rightFrom i (T.L i)

theorem R_unit (i : I) : UnitarySeq (T.R i) := by
  rw [R]
  split <;> exact (polar_unit _).adj.mul (T.unit _)

theorem cols (i : I) : T.R (u.col.mate i) = T.R i := by
  by_cases hi : i = v
  · subst i; simp [R,u.col.ne]
  by_cases hk : u.col.mate i = v
  · rw [R,R,ite_eq_left hk,ite_eq_right hi,u.col.mate_eq.mpr hk.symm]
  rw [R,R,ite_eq_right hk,ite_eq_right hi,T.columns i hi hk]

theorem cut_factor (i : I) :
    seqAdj (T.L i) * polarSeq (w.block i) * T.R i = if i = v then T.U else 1 := by
  by_cases hi : i = v
  · subst i
    rw [ite_eq_left rfl,R,ite_eq_left rfl,T.base,
      show seqAdj (1 : SeqMat w.Sizes) = 1 from funext fun _ => Matrix.conjTranspose_one,one_mul,
      U,connector,rightFrom,mul_assoc]
  rw [ite_eq_right hi,R,ite_eq_right hi,rightFrom,← mul_assoc, mul_assoc (seqAdj (T.L i)),
    (polar_unit _).right,mul_one,(T.unit _).left]

theorem factor (i : I) :
    seqAdj (T.L i) * w.block i * T.R i = T.H i * (if i = v then T.U else 1) := by
  rw [← T.cut_factor i,H,seqConj,seqAdj_adj]
  simp only [mul_assoc]
  rw [← mul_assoc (T.L i) (seqAdj (T.L i)),(T.unit i).right,one_mul,
    ← mul_assoc (rootSeq (w.block i)) (polarSeq (w.block i)),polar_left]

end TreeFrame

end StrongAdditivity.Regulation.Samples
