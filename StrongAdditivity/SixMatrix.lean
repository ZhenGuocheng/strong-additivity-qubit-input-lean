import StrongAdditivity.RankConsequences
import StrongAdditivity.BlockForm

/-! # Normalized matrix entropies and the six-block scalar maximum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

/-- Lemma S1(ii), with the scalar maximum attained independently of the block size. -/
theorem six_block_matrix (d : Slot → ℝ) :
    ∃ x : PureVector Slot,
      (∀ z : PureVector Slot, Jscalar (columns sixIso) (diagC d) z.amp ≤
        Jscalar (columns sixIso) (diagC d) x.amp) ∧
      ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
        (Y : Slot → Matrix D F ℂ), tupleMass Y = 1 →
        J₀ (columns sixIso) (diagC d) Y ≤ Jscalar (columns sixIso) (diagC d) x.amp := by
  obtain ⟨x,hx⟩ := scalar_maximum sixIso (diagC d)
  refine ⟨x,hx,?_⟩
  intro D F _ _ _ _ Y hy
  obtain ⟨z,hz⟩ := six_block (pack Y hy) d
  apply le_trans _ (hx z)
  rw [← J₀_eq,← Jscalar_eq,blocks_pack] at hz
  exact hz

variable {D F I : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I]

/-- Entropy of the normalized squared singular values. At zero the value is zero. -/
def matrixEntropy (X : Matrix D F ℂ) := (phi (hsSq X) - G X) / hsSq X

omit [DecidableEq F] in
theorem matrixEntropy_unit (X : Matrix D F ℂ) (h : hsSq X = 1) :
    matrixEntropy X = -G X := by simp [matrixEntropy,h]

omit [DecidableEq F] in
theorem matrixEntropy_zero : matrixEntropy (0 : Matrix D F ℂ) = 0 := by
  simp [matrixEntropy,hsSq]

omit [DecidableEq F] in
theorem matrixEntropy_scaled_state (X : Matrix D F ℂ) {p : ℝ} (hp : 0 < p) (ρ : State D)
    (h : X * Xᴴ = p • ρ.matrix) : matrixEntropy X = entropy ρ := by
  have he : hsSq X = p := by
    rw [hsSq,h,Matrix.trace_smul,ρ.trace_eq_one,Complex.real_smul,mul_one,Complex.ofReal_re]
  rw [matrixEntropy,he,G,h,g_scaled_state,sub_sub_cancel, mul_div_cancel_left₀ _ hp.ne']

theorem blocks_mass (y : PureVector (I × (D × F))) (i : I) :
    hsSq (blocks y i) = outcome y i := by
  rw [← HS_sq,← ip_self,ip,block_weight]

theorem measured_matrix_entropy (y : PureVector (I × (D × F))) :
    retained y = ∑ i, hsSq (blocks y i) * matrixEntropy (blocks y i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [matrixEntropy,blocks_mass]
  change outcome y i * ent (branch y i) =
    outcome y i * ((phi (outcome y i) - G (coeff (slice y i))) / outcome y i)
  rw [G_branch,sub_sub_cancel]
  by_cases hi : outcome y i = 0
  · rw [hi,zero_mul,zero_mul]
  · rw [mul_div_cancel₀ _ hi]

omit [DecidableEq D] [DecidableEq F] in
theorem six_unit_mass (Y : Slot → Matrix D F ℂ) :
    hsSq (combine (columns sixIso) Y) = tupleMass Y := by
  rw [← HS_sq,(columns_orthogonal sixIso).HS_sq_combine,tupleMass_eq]
  simp

def blockAt (Z : Matrix (Tri × D) (Tri × F) ℂ) (i j : Tri) : Matrix D F ℂ :=
  Z.submatrix (fun d => (i,d)) (fun f => (j,f))

def offBlocks (Z : Matrix (Tri × D) (Tri × F) ℂ) (s : Slot) :=
  blockAt Z (position s).1 (position s).2

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
theorem assemble_six (Z : Matrix (Tri × D) (Tri × F) ℂ) (hz : ∀ i, blockAt Z i i = 0) :
    combine (columns sixIso) (offBlocks Z) = Z := by
  ext ⟨i,d⟩ ⟨j,f⟩
  change (∑ s, (columns sixIso s).kronecker (offBlocks Z s)) (i,d) (j,f) = _
  rw [Matrix.sum_apply]
  change (∑ s, sixIso.matrix (i,j) s * offBlocks Z s d f) = Z (i,d) (j,f)
  by_cases he : i = j
  · subst j
    have hn (s : Slot) : (i,i) ≠ position s := by
      intro h
      exact (position_edge s).1 (by rw [← h])
    simp only [six_entry,hn,ite_false,zero_mul,Finset.sum_const_zero]
    exact (congrArg (fun M : Matrix D F ℂ => M d f) (hz i)).symm
  obtain ⟨s,hs⟩ := position_covers i j he
  rw [← hs]
  simp only [six_entry,position_injective.eq_iff,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change Z ((position s).1,d) ((position s).2,f) = _
  rw [hs]

end StrongAdditivity
