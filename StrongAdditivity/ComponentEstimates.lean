import StrongAdditivity.PaperComparison
import StrongAdditivity.FlagCoefficientGaps

/-! # Common constants for every component of the regularized objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix RelativeLog
open scoped MatrixOrder ComplexOrder
variable {I B E A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] [Fintype A] [DecidableEq A]
    {a b d M p c s δ : ℝ} {Y : I → CMatrix A} {u : Regulation I} {S : GainMap I}
    {K : I → Matrix B E ℂ} {C : CMatrix I}

omit [DecidableEq B] [DecidableEq E] in
theorem RegularComponent.estimates {side : Bool} (h : RegularComponent u B E d p S side)
    (ha : 0 < a) (ha' : a ≤ 1) (had : a ≤ d/4) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : 1 ≤ M) (hp : 0 < p) (hp' : p ≤ 1) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hδ : 0 < δ) (hy : GramFloor δ Y)
    (hc : ComparableGrams u.row.mate u.col.mate (M^2)⁻¹ Y)
    (hf : BothGaps S.K (b*(cutoff p)^2*Real.exp (-|c|))) :
    Estimates u S s a b M (cutoff p) c Y := by
  have hl := cutoff_pos hp
  exact both_sides ha ha' hb hb' hm hl (cutoff_small hp hp') hs hs' hδ hy hc h.row h.col
    (reduce_control h.weak (mul_pos ha hl) (mul_le_mul_of_nonneg_right (by linarith) hl.le))
    (reduce_control h.dual (mul_pos ha hl) (mul_le_mul_of_nonneg_right had hl.le)) hf

theorem all_cutoffs {l : Segment} (hl : 0 < l.val) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ cutoff p = l.val ∧ smoothLevel p = l := by
  have h : Continuous cutoff := continuous_id.pow 128
  have he : l.val ∈ Set.Icc (cutoff 0) (cutoff 1) := by
    simp only [cutoff, zero_pow (by decide : 128 ≠ 0), one_pow]
    exact l.property
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h.continuousOn he
  have hp' : 0 < p := hp.1.lt_of_ne (by
    intro h₀
    subst p
    simp [cutoff] at he
    exact hl.ne he)
  exact ⟨p,hp',hp.2,he,Subtype.ext ((level_eq hp' hp.2).trans he)⟩

/-- The constants precede all size, scale, label and probe parameters. The full
component includes the flag, with c = 0. The two probes are unscaled. -/
def AllEstimates (h : CycleData u K C d) : Prop :=
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 0 < base I a b ∧ 0 < upper I ∧ 0 < 2 * logConstant I a b ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (Y : I → CMatrix A)
      (M δ : ℝ) (l : Segment), 1 ≤ M → 0 < δ → 0 < l.val → l.val ≤ 1/2 →
      GramFloor δ Y → ComparableGrams u.row.mate u.col.mate (M^2)⁻¹ Y →
      Estimates u (GainMap.full K h.regular.orthogonal) 1 a b M l.val 0 Y ∧
      (∀ (i : I) (c r : ℝ),
        Estimates u (rowMap (u.row.ne i).symm (coordinates (c,r))) 2 a b M l.val c Y ∧
        Estimates u (colMap (u.col.ne i).symm (coordinates (c,r))) 2 a b M l.val c Y) ∧
      (∀ (i : I) (t : Segment), l.val ≤ t.val →
        Estimates u (signMap l u.row i t) 1 a b M l.val 0 Y ∧
        Estimates u (signAdj l u.col i t) 1 a b M l.val 0 Y)

theorem component_with_gaps (h : CycleData u K C d)
    (gaps : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ BothGaps K q) : AllEstimates h := by
  obtain ⟨q,hq,hq',hf⟩ := gaps
  let a := min d (1/2) / 4
  let b := min q (pairGap I)
  have hd := h.regular.pos
  have hd' := h.small
  have ha : 0 < a := div_pos (lt_min hd (by norm_num)) (by norm_num)
  have ha₁ : a ≤ d/4 := by unfold a; gcongr; exact min_le_left _ _
  have ha' : a ≤ 1 := by linarith
  have hb : 0 < b := lt_min hq (pairGap_bounds I).1
  have hb' : b ≤ 1 := (min_le_left _ _).trans hq'
  refine ⟨a,b,ha,hb,base_pos I ha hb,zero_lt_one.trans_le (upper_one I),
    mul_pos two_pos (constant_pos I a b),?_⟩
  intro A _ _ Y M δ l hm hδ hl hl' hy hc
  obtain ⟨p,hp,hp',he,he'⟩ := all_cutoffs hl
  have hv : cutoff p ≤ 1/2 := he.trans_le hl'
  have hw : 0 < (smoothLevel p).val := by rw [he']; exact hl
  have hh : (smoothLevel p).val ≤ 1/2 := by rw [he']; exact hl'
  have hgap (c : ℝ) : b * cutoff p ^ 2 * Real.exp (-|c|) ≤
      pairGap I * cutoff p ^ 2 * Real.exp (-|c|) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right q _) (sq_nonneg _)) (Real.exp_pos _).le
  have h₀ : b * cutoff p ^ 2 * Real.exp (-|(0:ℝ)|) ≤ q := by
    rw [abs_zero,neg_zero,Real.exp_zero,mul_one]
    exact (mul_le_of_le_one_right hb.le
      (pow_le_one₀ (cutoff_pos hp).le (cutoff_small hp hp'))).trans (min_le_left _ _)
  rw [← he]
  refine ⟨(full_regular h hp hp').estimates ha ha' ha₁ hb hb' hm hp hp' le_rfl one_le_two
    hδ hy hc (hf.weaken h₀),?_,?_⟩
  · intro i c r
    obtain ⟨h₁,h₂⟩ := both_probes u B E i (lt_min hd (by norm_num : (0:ℝ) < 1/2))
      (min_le_right _ _) hp hp' (coordinates (c,r))
    have hg {i k : I} (h : i ≠ k) := probe_gaps (cutoff_pos hp) hv h
    exact ⟨h₁.estimates ha ha' le_rfl hb hb' hm hp hp' one_le_two le_rfl hδ hy hc
      ((hg (u.row.ne i).symm c r).1.weaken (hgap c)),
      h₂.estimates ha ha' le_rfl hb hb' hm hp hp' one_le_two le_rfl hδ hy hc
      ((hg (u.col.ne i).symm c r).2.weaken (hgap c))⟩
  intro i t ht
  obtain ⟨h₁,h₂⟩ := sign_regular u B E i hd hd' hp hp' hv t
  have hg (m : Matching I) := sign_gaps hw hh
    (show (smoothLevel p).val ≤ t.val by rw [level_eq hp hp']; exact ht) m i
  have heq : (smoothLevel p).val = cutoff p := level_eq hp hp'
  have hb₀ := hgap 0
  rw [← heq] at hb₀
  rw [← he']
  have h₃ := (hg u.row).1.weaken hb₀
  have h₄ := (hg u.col).2.weaken hb₀
  rw [heq] at h₃ h₄
  exact ⟨h₁.estimates ha ha' ha₁ hb hb' hm hp hp' le_rfl one_le_two hδ hy hc h₃,
    h₂.estimates ha ha' ha₁ hb hb' hm hp hp' le_rfl one_le_two hδ hy hc h₄⟩

/-- The five rows of the factorization table, using the singular-value frames
for the first row and the two-label factors in both orientations for the others. -/
theorem component_estimates (h : CycleData u (flagged d K) C d) : AllEstimates h :=
  component_with_gaps h (CoefficientFrame.flag_floor h.regular.pos h.small)

theorem general_estimates (h : CycleData u K C d) : AllEstimates h :=
  component_with_gaps h (fixed_gaps K)

end StrongAdditivity.IntegralProbe
