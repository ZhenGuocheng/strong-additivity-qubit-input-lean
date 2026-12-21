import StrongAdditivity.RootSequence

/-! # Passing between a block weight and its positive square root -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem leftRoot_herm (X : CMatrix A) : (leftRoot X).IsHermitian :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian

theorem leftRoot_sq (X : CMatrix A) : leftRoot X * leftRoot X = X * Xᴴ :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg

theorem leftRoot_hs (X M : CMatrix A) : HS (M * leftRoot X) = HS (M * X) := by
  rw [HS_sqrt,HS_sqrt,hsSq,hsSq,conjTranspose_mul,conjTranspose_mul,
    (leftRoot_herm X).eq,← Matrix.mul_assoc,Matrix.mul_assoc M (leftRoot X),leftRoot_sq]
  simp only [Matrix.mul_assoc]

section
variable {D : ℕ → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    {s : DecayScale} {X M N L : SeqMat D}

@[simp] theorem rootSeq_adj (X : SeqMat D) : seqAdj (rootSeq X) = rootSeq X :=
  funext fun j => (leftRoot_herm (X j)).eq

theorem rootSeq_sq (X : SeqMat D) : rootSeq X * rootSeq X = X * seqAdj X :=
  funext fun j => leftRoot_sq (X j)

theorem near_root_iff :
    s.Near (M * rootSeq X) (N * rootSeq X) ↔ s.Near (M * X) (N * X) := by
  rw [DecayScale.Near,DecayScale.Near,← sub_mul,← sub_mul]
  simp only [DecayScale.Tiny,rootSeq,Pi.mul_apply,leftRoot_hs]

theorem root_replace (hl : seqAdj L = L)
    (h₁ : s.Near (M * X) (L * X)) (h₂ : s.Near (seqAdj M * X) (L * X))
    (hc : s.Near (rootSeq X * M) (M * rootSeq X)) :
    s.Near (rootSeq X * L) (L * rootSeq X) := by
  have he := (near_root_iff.mpr h₂).adj
  rw [seqAdj_mul,seqAdj_mul,seqAdj_adj,rootSeq_adj,hl] at he
  exact he.symm.trans (hc.trans (near_root_iff.mpr h₁))

end
end StrongAdditivity
