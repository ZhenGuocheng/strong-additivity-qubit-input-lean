import StrongAdditivity.CycleData
import StrongAdditivity.CombinedGram

/-! # Uniform structural bounds for the components of the regulated score -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {a : ℝ} {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I}

def gramFactor (I : Type) [Fintype I] (a r : ℝ) := (Fintype.card I : ℝ)^2 * (r/a)

theorem gramFactor_ge (I : Type) [Fintype I] [Nonempty I] (ha : 0 < a) (ha' : a ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) : r ≤ gramFactor I a r := by
  have hi : (1:ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  exact (le_div_self hr ha ha').trans (le_mul_of_one_le_left (div_nonneg hr ha.le) (one_le_pow₀ hi))

def GramControl (K : I → Matrix B E ℂ) (a : ℝ) :=
  ∀ {D F : Type} [Fintype D] [Fintype F] {Y Z : I → Matrix D F ℂ} {r : ℝ},
    0 ≤ r → (∀ i, Z i * (Z i)ᴴ ≤ r • (Y i * (Y i)ᴴ)) →
    combine K Z * (combine K Z)ᴴ ≤ gramFactor I a r • (combine K Y * (combine K Y)ᴴ)

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] in
theorem gramControl_of_lower (hl : GramLowerBound K a) (ha : 0 < a) : GramControl K a := by
  intro D F _ _ Y Z r hr hg
  exact GramLowerBound.transfer hl ha hr hg

theorem rowLink_control (i j : I) {t : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (ha' : a ≤ 1) :
    GramControl (rowLink i j t) a := by
  intro D F _ _ Y Z r hr hg
  let _ : Nonempty I := ⟨i⟩
  apply le_trans _ (smul_le_smul_of_nonneg_right (gramFactor_ge I ha ha' hr)
    (posSemidef_self_mul_conjTranspose _).nonneg)
  rw [rowLink_gram i j ht,rowLink_gram i j ht,← Matrix.kronecker_smul,smul_add,
    smul_comm r t]
  exact tensor_mono_left zero_le_one (add_le_add (hg i) (smul_le_smul_of_nonneg_left (hg j) ht))

theorem CycleData.component (h : CycleData u K C a) (l : Regulation.Label I) :
    let S := u.component h.regular.orthogonal l
    RowSupport u.row S.K ∧ RowSupport u.col (adjBlocks S.K) ∧
      (GramControl S.K a ∨ GramControl (adjBlocks S.K) a) := by
  rcases l with _|⟨(_|_),k,i⟩
  · exact ⟨h.row,h.col,Or.inl (gramControl_of_lower h.regular.left h.regular.pos)⟩
  · let T := rowLink i (u.col.mate i) (u.p^k)
    change RowSupport u.row (adjBlocks T) ∧ RowSupport u.col (adjBlocks (adjBlocks T)) ∧
      (GramControl (adjBlocks T) a ∨ GramControl (adjBlocks (adjBlocks T)) a)
    rw [adjBlocks_adj]
    exact ⟨RowSupport.link_adj _ _ _ _,RowSupport.link _ _ _,Or.inr
      (rowLink_control _ _ (pow_nonneg u.p_pos.le k) h.regular.pos h.small)⟩
  · exact ⟨RowSupport.link _ _ _,RowSupport.link_adj _ _ _ _,Or.inl
      (rowLink_control _ _ (pow_nonneg u.p_pos.le k) h.regular.pos h.small)⟩

end StrongAdditivity
