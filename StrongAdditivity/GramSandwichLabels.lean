import StrongAdditivity.LabelGram

/-! # Comparing the output Gram with the weighted label reference -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}

def gramSum (K : I → Matrix B E ℂ) (N : I → CMatrix A) :=
  ∑ i, (K i * (K i)ᴴ) ⊗ₖ N i

def ratio (I : Type) [Fintype I] (a r : ℝ) := (Fintype.card I : ℝ) * gramFactor I a r

omit [DecidableEq I] in
theorem ratio_large [Nonempty I] (ha : 0 < a) (ha' : a ≤ 1) {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ ratio I a r := by
  have hh : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact one_le_mul_of_one_le_of_one_le hh (hr.trans (gramFactor_ge I ha ha' (by linarith)))

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] [DecidableEq A] in
theorem output_upper (K : I → Matrix B E ℂ) (hn : ∀ i, Y i * (Y i)ᴴ ≤ N i) :
    combine K Y * (combine K Y)ᴴ ≤ (Fintype.card I : ℝ) • gramSum K N := by
  apply (gram_of_sum fun i => K i ⊗ₖ Y i).trans
  apply smul_le_smul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  exact tensor_mono_left (posSemidef_self_mul_conjTranspose _).nonneg (hn i)

omit [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem reference_piece {r : ℝ} (h : GramControl K a) (hr : 0 ≤ r)
    (hn : ∀ i, (N i).PosDef) (hu : ∀ i, N i ≤ r • (Y i * (Y i)ᴴ)) (i : I) :
    (K i * (K i)ᴴ) ⊗ₖ N i ≤ gramFactor I a r • (combine K Y * (combine K Y)ᴴ) := by
  let W := CFC.sqrt (N i)
  have hw : W * Wᴴ = N i := by
    have hs : W.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    rw [hs.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hn i).posSemidef.nonneg
  have he (j : I) : ((Pi.single i W : I → CMatrix A) j) * ((Pi.single i W : I → CMatrix A) j)ᴴ ≤ r • (Y j * (Y j)ᴴ) := by
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,hw]
      exact hu _
    rw [Pi.single_eq_of_ne hj,Matrix.zero_mul]
    exact smul_nonneg hr (posSemidef_self_mul_conjTranspose _).nonneg
  have ht := h (Z := (Pi.single i W : I → CMatrix A)) hr he
  rw [combine_single,Matrix.kronecker,conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hw] at ht
  exact ht

omit [DecidableEq B] [DecidableEq E] in
theorem output_lower [Nonempty I] (h : GramControl K a) (ha : 0 < a) (ha' : a ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) (hn : ∀ i, (N i).PosDef) (hu : ∀ i, N i ≤ r • (Y i * (Y i)ᴴ)) :
    (ratio I a r)⁻¹ • gramSum K N ≤ combine K Y * (combine K Y)ᴴ := by
  have hl := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => reference_piece h (zero_le_one.trans hr) hn hu i
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at hl
  have hp := zero_lt_one.trans_le (ratio_large (I := I) ha ha' hr)
  exact (smul_le_smul_of_nonneg_left hl (inv_nonneg.mpr hp.le)).trans_eq
    (inv_smul_smul₀ hp.ne' _)

end StrongAdditivity.RelativeLog
