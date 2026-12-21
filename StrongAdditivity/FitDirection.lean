import StrongAdditivity.LabelLifts

/-! # Selecting a relatively bounded direction separately on each component -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {u : Regulation I} {Y N W D T Z : I → CMatrix A} {a r c : ℝ} {S : GainMap I}

omit [DecidableEq A] in
theorem RelativeGram.mono {V Z : CMatrix A} (h : RelativeGram V Z r) (hr : r ≤ c) :
    RelativeGram V Z c :=
  ⟨h.left.trans (smul_le_smul_of_nonneg_right hr (posSemidef_self_mul_conjTranspose _).nonneg),
   h.right.trans (smul_le_smul_of_nonneg_right hr (posSemidef_conjTranspose_mul_self _).nonneg)⟩

structure GainMap.Fit (S : GainMap I) (Y D T Z : I → CMatrix A) (c : ℝ) : Prop where
  choice : Z = D ∨ Z = T
  selected : S.Relative Y Z c
  d : ∀ i, RelativeGram (Y i) (D i) c
  t : ∀ i, RelativeGram (Y i) (T i) c
  left : combine S.K T * (combine S.K T)ᴴ ≤ c • (combine S.K Y * (combine S.K Y)ᴴ)
  right : (combine S.K D)ᴴ * combine S.K D ≤ c • ((combine S.K Y)ᴴ * combine S.K Y)

namespace Actions
variable (h : Actions u Y N W r)
include h

theorem right_full (hr : RowSupport u.row S.K) :
    (combine S.K (act N Y))ᴴ * combine S.K (act N Y) ≤
      r^2 • ((combine S.K Y)ᴴ * combine S.K Y) := by
  obtain ⟨M,hm,hb⟩ := hr.lift h.pos.le h.row h.normN
  exact hm.right_gram Y (fun i => op_square (hb i))

theorem left_full (hc : RowSupport u.col (adjBlocks S.K)) :
    combine S.K (revAct W Y) * (combine S.K (revAct W Y))ᴴ ≤
      r^2 • (combine S.K Y * (combine S.K Y)ᴴ) := by
  obtain ⟨M,hm,hb⟩ := hc.lift h.pos.le h.col h.normW
  have he := hm.right_gram (adjBlocks Y) (fun i => op_square (hb i))
  rw [← adj_revAct,combine_adj,combine_adj,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at he
  exact he

theorem fit [Nonempty I] (ha : 0 < a) (ha' : a ≤ 1) (hr : RowSupport u.row S.K)
    (hc : RowSupport u.col (adjBlocks S.K))
    (hg : GramControl S.K a ∨ GramControl (adjBlocks S.K) a) :
    ∃ Z, S.Fit Y (act N Y) (revAct W Y) Z (gramFactor I a (r^2)) := by
  have hu := gramFactor_ge I ha ha' (sq_nonneg r)
  have hd (i : I) := (h.relativeN i).mono hu
  have ht (i : I) := (h.relativeW i).mono hu
  have hl := (h.left_full (S := S) hc).trans
    (smul_le_smul_of_nonneg_right hu (posSemidef_self_mul_conjTranspose _).nonneg)
  have hb := (h.right_full (S := S) hr).trans
    (smul_le_smul_of_nonneg_right hu (posSemidef_conjTranspose_mul_self _).nonneg)
  rcases hg with hg|hg
  · exact ⟨_,Or.inl rfl,⟨hd,hg (sq_nonneg r) h.left,hb⟩,hd,ht,hl,hb⟩
  · have he := hg (Y := adjBlocks Y) (Z := adjBlocks (revAct W Y)) (sq_nonneg r)
      (fun i => (h.relativeW i).adj.left)
    rw [combine_adj,combine_adj,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at he
    exact ⟨_,Or.inr rfl,⟨ht,hl,he⟩,hd,ht,hl,hb⟩

end Actions
end StrongAdditivity
