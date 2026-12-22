import StrongAdditivity.ProbeTrial
import StrongAdditivity.FitMass

/-! # Admissible maps with a prescribed side for the comparison -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {u : Regulation I} {a : ℝ} {S : GainMap I}

/-- The Boolean marks which action supplies the relatively bounded direction. -/
structure Admissible (u : Regulation I) (B E : Type) [Fintype B] [Fintype E]
    (a : ℝ) (S : GainMap I) (left : Bool) : Prop where
  row : RowSupport u.row S.K
  col : RowSupport u.col (adjBlocks S.K)
  gram : if left then GramControl S.K a else GramControl (adjBlocks S.K) a
  factor : S.factor ≤ variationFactor I B
  dimB : Fintype.card S.B ≤ Fintype.card B + 2
  dimE : Fintype.card S.E ≤ Fintype.card E + 2

variable {A : Type} [Fintype A] [DecidableEq A] {N W Y : I → CMatrix A} {r : ℝ}
    {left : Bool}

theorem Admissible.fit [Nonempty I] (h : Admissible u B E a S left)
    (ha : 0 < a) (ha' : a ≤ 1) (g : Actions u Y N W r) :
    S.Fit Y (act N Y) (revAct W Y) (if left then act N Y else revAct W Y)
      (gramFactor I a (r^2)) := by
  have hu := gramFactor_ge I ha ha' (sq_nonneg r)
  have hd (i : I) := (g.relativeN i).mono hu
  have ht (i : I) := (g.relativeW i).mono hu
  have hl := (g.left_full (S := S) h.col).trans
    (smul_le_smul_of_nonneg_right hu (posSemidef_self_mul_conjTranspose _).nonneg)
  have hb := (g.right_full (S := S) h.row).trans
    (smul_le_smul_of_nonneg_right hu (posSemidef_conjTranspose_mul_self _).nonneg)
  cases left
  · have hg : GramControl (adjBlocks S.K) a := h.gram
    have he := hg (Y := adjBlocks Y) (Z := adjBlocks (revAct W Y)) (sq_nonneg r)
      (fun i => (g.relativeW i).adj.left)
    rw [combine_adj,combine_adj,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at he
    exact ⟨Or.inr rfl,⟨ht,hl,he⟩,hd,ht,hl,hb⟩
  · have hg : GramControl S.K a := h.gram
    exact ⟨Or.inl rfl,⟨hd,hg (sq_nonneg r) g.left,hb⟩,hd,ht,hl,hb⟩

theorem full [DecidableEq B] [DecidableEq E] {K : I → Matrix B E ℂ} {C : CMatrix I}
    (h : CycleData u K C a) : Admissible u B E a (GainMap.full K h.regular.orthogonal) true := by
  refine ⟨h.row,h.col,gramControl_of_lower h.regular.left h.regular.pos,?_,
    Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  change holderFactor I B ≤ holderFactor I B + holderFactor I Unit + holderFactor I Bool
  linarith [holderFactor_nonneg I Unit,holderFactor_nonneg I Bool]

theorem pair (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    (ha : 0 < a) (ha' : a ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Admissible u B E a (GainMap.pair (u.row.ne i).symm ht ht') true ∧
    Admissible u B E a (GainMap.pair (u.col.ne i).symm ht ht').adj false := by
  have hb := holderFactor_nonneg I B
  have h₁ := holderFactor_nonneg I Unit
  have h₂ := holderFactor_nonneg I Bool
  constructor
  · refine ⟨RowSupport.link _ _ _,RowSupport.link_adj _ _ _ _,
      rowLink_control _ _ ht ha ha',?_,?_,?_⟩
    · change holderFactor I Unit ≤ _
      unfold variationFactor
      linarith
    · change 1 ≤ _
      omega
    · change 2 ≤ _
      omega
  · let L := rowLink i (u.col.mate i) t
    refine ⟨RowSupport.link_adj _ _ _ _,?_,?_,?_,?_,?_⟩
    · change RowSupport u.col (adjBlocks (adjBlocks L))
      rw [adjBlocks_adj]
      exact RowSupport.link _ _ _
    · change GramControl (adjBlocks (adjBlocks L)) a
      rw [adjBlocks_adj]
      exact rowLink_control _ _ ht ha ha'
    · change holderFactor I Bool ≤ _
      unfold variationFactor
      linarith
    · change 2 ≤ _
      omega
    · change 1 ≤ _
      omega

end StrongAdditivity.IntegralProbe
