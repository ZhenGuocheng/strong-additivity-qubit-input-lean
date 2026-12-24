import StrongAdditivity.PaperFactors
import StrongAdditivity.CoefficientGaps

/-! # The two output sandwiches and the two relative logarithms, with the original scales -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix IntegralProbe
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] [Fintype A] [DecidableEq A]
    {a b M l c s δ : ℝ} {Y : I → CMatrix A} {u : Regulation I} {S : GainMap I}

omit [DecidableEq I] [Nonempty I] [DecidableEq B] [DecidableEq E] in
theorem reduce_control {K : I → Matrix B E ℂ} (hg : GramControl K a)
    (hb : 0 < b) (h : b ≤ a) : GramControl K b := by
  intro D F _ _ Y Z r hr hz
  apply (hg hr hz).trans
  exact smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr hb h) (sq_nonneg _))
    (posSemidef_self_mul_conjTranspose _).nonneg

/-- Both reference families use exactly the incident row or column sum on each
used label. The column condition is expressed with the adjoint coefficients. -/
def Estimates (u : Regulation I) (S : GainMap I) (s a b M l c : ℝ) (Y : I → CMatrix A) : Prop :=
  let V := s • combine S.K Y
  let q := lowerScale I a b M l c
  let C := 2 * logConstant I a b * complexity M l c
  (∃ R : S.B → CMatrix A, Respects S.K (reference u.row Y) R ∧
    (∀ i, (R i).PosDef) ∧
    q • restricted S.K R ≤ V * Vᴴ ∧ V * Vᴴ ≤ upper I • restricted S.K R) ∧
  (∃ T : S.E → CMatrix A, Respects (adjBlocks S.K) (reference u.col (adjBlocks Y)) T ∧
    (∀ i, (T i).PosDef) ∧
    q • restricted (adjBlocks S.K) T ≤ Vᴴ * V ∧ Vᴴ * V ≤ upper I • restricted (adjBlocks S.K) T) ∧
  ∀ Z : I → CMatrix A,
    HS (logLeft V * (s • combine S.K Z) -
      s • combine S.K (fun i => logLeft (Y i) * Z i)) ≤ C * √(tupleMass Z) ∧
    HS ((s • combine S.K Z) * logRight V -
      s • combine S.K (fun i => Z i * logRight (Y i))) ≤ C * √(tupleMass Z)

theorem one_side {m : Matching I} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : 1 ≤ M) (hl : 0 < l) (hl' : l ≤ 1) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hy : ∀ i, (rowG Y i).PosDef) (hc : ∀ i, (M^2)⁻¹ • rowG Y (m.mate i) ≤ rowG Y i)
    (hr : RowSupport m S.K) (hg : GramControl S.K (a*l))
    (hf : (b*l^2*Real.exp (-|c|)) • activePart (total S.K) ≤ total S.K) :
    (∃ R : S.B → CMatrix A, Respects S.K (reference m Y) R ∧ (∀ i, (R i).PosDef) ∧
      lowerScale I a b M l c • restricted S.K R ≤ (s • combine S.K Y) * (s • combine S.K Y)ᴴ ∧
      (s • combine S.K Y) * (s • combine S.K Y)ᴴ ≤ upper I • restricted S.K R) ∧
    ∀ Z, HS (s • left S s Y Z) ≤ 2 * logConstant I a b * complexity M l c * √(tupleMass Z) := by
  have h₀ := mul_pos ha hl
  have h₁ := (mul_le_of_le_one_right ha.le hl').trans ha'
  have hx : 0 < (M^2)⁻¹ := by have := zero_lt_one.trans_le hm; positivity
  have hx' : (M^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  constructor
  · obtain ⟨R,hR,hR'⟩ := reference_lift hr hy
    have hk (i : I) : hsSq (S.K i) ≤ 1 := (S.orthogonal.weight i).trans_le (S.bounded i)
    have hh := sandwich hg h₀ h₁ hy hx hx' hc hR hR' hk hf hs hs'
    rw [lower_eq I ha hm hl b c] at hh
    exact ⟨R,hR,hR',hh⟩
  intro Z
  have ht := range_log S hg h₀ h₁ hy hx hx' hc hr (by positivity) (gap_small hb' hl hl' c)
    hf hs hs' Z
  have hv := ht.trans (mul_le_mul_of_nonneg_right (factor_bound I ha hb hm hl c)
    (Real.sqrt_nonneg _))
  rw [HS_smul,abs_of_nonneg (zero_le_one.trans hs),mul_assoc 2,mul_assoc 2]
  exact mul_le_mul hs' hv (HS_nonneg _) two_pos.le

theorem both_sides (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : 1 ≤ M) (hl : 0 < l) (hl' : l ≤ 1) (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hδ : 0 < δ) (hy : GramFloor δ Y)
    (hc : ComparableGrams u.row.mate u.col.mate (M^2)⁻¹ Y)
    (hr : RowSupport u.row S.K) (ht : RowSupport u.col (adjBlocks S.K))
    (hg : GramControl S.K (a*l)) (hg' : GramControl (adjBlocks S.K) (a*l))
    (hf : BothGaps S.K (b*l^2*Real.exp (-|c|))) : Estimates u S s a b M l c Y := by
  have hd := ((Matrix.PosDef.one : (1 : CMatrix A).PosDef).smul hδ).isStrictlyPositive
  have he (i : I) : rowG (adjBlocks Y) i = colG Y i := by
    rw [rowG,colG,adjBlocks,conjTranspose_conjTranspose]
  obtain ⟨h₁,h₂⟩ := one_side (S := S) (Y := Y) ha ha' hb hb' hm hl hl' hs hs'
    (fun i => Matrix.isStrictlyPositive_iff_posDef.mp (hd.of_le (hy i).1)) hc.1 hr hg hf.1
  obtain ⟨⟨T,hT,hT',hL,hU⟩,h₃⟩ := one_side (S := S.adj) (Y := adjBlocks Y)
    ha ha' hb hb' hm hl hl' hs hs'
    (fun i => by rw [he]; exact Matrix.isStrictlyPositive_iff_posDef.mp (hd.of_le (hy i).2))
    (fun i => by rw [he,he]; exact hc.2 i) ht hg' hf.2
  have had : s • combine S.adj.K (adjBlocks Y) = (s • combine S.K Y)ᴴ := by
    rw [conjTranspose_smul,star_trivial,← combine_adj]
    rfl
  have hh := congrArg (fun W : Matrix (S.E × A) (S.B × A) ℂ => W * Wᴴ) had
  simp only [conjTranspose_conjTranspose] at hh
  refine ⟨h₁,⟨T,hT,hT',hL.trans_eq hh,hh.symm.trans_le hU⟩,fun Z => ⟨?_,?_⟩⟩
  · rw [Matrix.mul_smul,← smul_sub]
    exact h₂ Z
  · have h := h₃ (adjBlocks Z)
    rw [left_adj,tupleMass_adj] at h
    change HS (s • (right S s Y Z)ᴴ) ≤ _ at h
    rw [HS_smul,HS_adj,← HS_smul] at h
    rw [Matrix.smul_mul,← smul_sub]
    exact h

end StrongAdditivity.RelativeLog
