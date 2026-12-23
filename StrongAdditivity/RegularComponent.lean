import StrongAdditivity.ShearGram
import StrongAdditivity.SignAverage
import StrongAdditivity.AverageBounds

/-! # Two-sided Gram control of full, signed and two-label components -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {u : Regulation I} {a p : ℝ} {S : GainMap I}

structure RegularComponent (u : Regulation I) (B E : Type) [Fintype B] [Fintype E]
    (a p : ℝ) (S : GainMap I) (b : Bool) : Prop extends Admissible u B E a S b where
  weak : GramControl S.K (a*cutoff p)
  dual : GramControl (adjBlocks S.K) (a/4*cutoff p)

theorem regular_of_left (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (h : Admissible u B E a S true) (ht : GramControl (adjBlocks S.K) (a/4*cutoff p)) :
    RegularComponent u B E a p S true := by
  refine ⟨h,?_,ht⟩
  have hg : GramControl S.K a := h.gram
  intro D F _ _ Y Z r hr hz
  apply (hg hr hz).trans
  refine smul_le_smul_of_nonneg_right ?_ (posSemidef_self_mul_conjTranspose _).nonneg
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_left hr (mul_pos ha (cutoff_pos hp))
    (mul_le_of_le_one_right ha.le (cutoff_small hp hp'))

theorem sign_regular (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) (hl : cutoff p ≤ 1/2) (t : Segment) :
    RegularComponent u B E a p (signMap (smoothLevel p) u.row i t) true ∧
    RegularComponent u B E a p (signAdj (smoothLevel p) u.col i t) false := by
  obtain ⟨hr,hc⟩ := sign_ok u B E i ha ha' (smoothLevel p) t
  have hd (m : Matching I) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
      GramControl (signAdj (smoothLevel p) m i t).K (b*cutoff p) := by
    apply sign_adj_control _ _ _ _ (mul_pos hb (cutoff_pos hp))
    · rw [level_eq hp hp']
      exact mul_le_mul_of_nonneg_right (by linarith) (cutoff_pos hp).le
    rwa [level_eq hp hp']
  refine ⟨regular_of_left ha hp hp' hr (hd _ _ (by positivity) (by linarith)),hc,hd _ _ ha ha',?_⟩
  change GramControl (adjBlocks (adjBlocks (signMap (smoothLevel p) u.col i t).K)) _
  rw [adjBlocks_adj]
  exact sign_control _ _ _ _ (mul_pos (by positivity) (cutoff_pos hp))
    ((mul_le_of_le_one_right (by positivity) (cutoff_small hp hp')).trans (by linarith))

theorem full_regular [DecidableEq B] [DecidableEq E] {K : I → Matrix B E ℂ} {C : CMatrix I}
    (h : CycleData u K C a) (hp : 0 < p) (hp' : p ≤ 1) :
    RegularComponent u B E a p (GainMap.full K h.regular.orthogonal) true := by
  have ha := h.regular.pos
  apply regular_of_left ha hp hp' (full h)
  have hg : GramControl (adjBlocks K) a := gramControl_of_lower h.regular.right ha
  intro D F _ _ Y Z r hr hz
  apply (hg hr hz).trans
  refine smul_le_smul_of_nonneg_right ?_ (posSemidef_self_mul_conjTranspose _).nonneg
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_left hr (mul_pos (by positivity) (cutoff_pos hp))
    ((mul_le_of_le_one_right (by positivity) (cutoff_small hp hp')).trans (by linarith))

theorem both_probes (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1) (z : Parameter) :
    RegularComponent u B E a p (rowMap (u.row.ne i).symm z) true ∧
    RegularComponent u B E a p (colMap (u.col.ne i).symm z) true := by
  have hp₁ : 0 < a/4 * cutoff p := mul_pos (by positivity) (cutoff_pos hp)
  have hp₂ : a/4 * cutoff p ≤ 1/4 :=
    (mul_le_of_le_one_right (by positivity) (cutoff_small hp hp')).trans (by linarith)
  exact ⟨regular_of_left ha hp hp' (row_ok u B E i ha ha' z)
      (Lower.control (Lower.weaken (adj_row_lower (u.row.ne i).symm z) hp₂) hp₁),
    regular_of_left ha hp hp' (col_ok u B E i ha ha' z)
      (Lower.control (Lower.weaken (adj_col_lower (u.col.ne i).symm z) hp₂) hp₁)⟩

end StrongAdditivity.IntegralProbe
