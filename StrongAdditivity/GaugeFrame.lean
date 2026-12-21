import StrongAdditivity.ScoreGauge
import StrongAdditivity.SequenceConjugation

/-! # Absorbing a final common eigenbasis into both coordinate changes -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} {u : Regulation I} {s : DecayScale} {L R : I → SeqMat A}

def basisSeq (U : (j : ℕ) → BasisU (A j)) : SeqMat A := fun j => (U j : CMatrix (A j))

theorem basisSeq_unit (U : (j : ℕ) → BasisU (A j)) : UnitarySeq (basisSeq U) :=
  ⟨funext fun j => (U j).2.1,funext fun j => (U j).2.2⟩

def coordinate (L : I → SeqMat A) (U : (j : ℕ) → BasisU (A j))
    (j : ℕ) (i : I) := seqAdj (L i * basisSeq U) j

theorem coordinate_gauge (hl : ∀ i, UnitarySeq (L i)) (hr : ∀ i, UnitarySeq (R i))
    (h₁ : ∀ i, L (u.row.mate i) = L i) (h₂ : ∀ i, R (u.col.mate i) = R i)
    (U : (j : ℕ) → BasisU (A j)) (j : ℕ) :
    Gauge u (coordinate L U j) (coordinate R U j) where
  row i := by rw [coordinate,coordinate,h₁]
  col i := by rw [coordinate,coordinate,h₂]
  left i := congrFun ((hl i).mul (basisSeq_unit U)).adj.left j
  right i := congrFun ((hr i).mul (basisSeq_unit U)).adj.left j

theorem coordinate_value (L R X : I → SeqMat A) (U : (j : ℕ) → BasisU (A j)) (i : I) :
    (fun j => changeBlocks (coordinate L U j) (coordinate R U j) (fun k => X k j) i) =
      seqConj (seqAdj (basisSeq U)) (seqAdj (L i) * X i * R i) := by
  change seqAdj (L i * basisSeq U) * X i * seqAdj (seqAdj (R i * basisSeq U)) = _
  simp only [seqAdj_adj,seqAdj_mul,seqConj,mul_assoc]

theorem coordinate_near (L R X : I → SeqMat A) (U : (j : ℕ) → BasisU (A j)) (i : I)
    {Z : SeqMat A} {z : (j : ℕ) → A j → ℂ}
    (he : s.Near (seqAdj (L i) * X i * R i) Z)
    (hz : ∀ j, inFrame (U j) (Z j) = Matrix.diagonal (z j)) :
    s.Near (fun j => Matrix.diagonal (z j))
      (fun j => changeBlocks (coordinate L U j) (coordinate R U j) (fun k => X k j) i) := by
  rw [coordinate_value]
  have hd : seqConj (seqAdj (basisSeq U)) Z = fun j => Matrix.diagonal (z j) := by
    rw [seqConj,seqAdj_adj]
    exact funext hz
  rw [← hd]
  exact he.symm.conj (basisSeq_unit U).adj

end StrongAdditivity
