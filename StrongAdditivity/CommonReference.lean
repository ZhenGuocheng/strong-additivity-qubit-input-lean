import StrongAdditivity.BlockOrder
import StrongAdditivity.BlockForm

/-! # Choosing a control matrix of dimension-independent trace -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E D F : Type} [Fintype I] [Fintype B] [DecidableEq B]
  [Fintype E] [Fintype D] [DecidableEq D] [Fintype F]

def gramTotal (Y : I → Matrix D F ℂ) : CMatrix D := ∑ i, Y i * (Y i)ᴴ

omit [DecidableEq D] in
theorem gramTotal_nonneg (Y : I → Matrix D F ℂ) : 0 ≤ gramTotal Y :=
  Finset.sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq D] in
theorem gramTotal_contains (Y : I → Matrix D F ℂ) (i : I) :
    Y i * (Y i)ᴴ ≤ gramTotal Y :=
  Finset.single_le_sum (f := fun j => Y j * (Y j)ᴴ)
    (fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg) (Finset.mem_univ i)

omit [DecidableEq D] in
theorem gramTotal_trace (Y : I → Matrix D F ℂ) :
    (gramTotal Y).trace.re = tupleMass Y := by
  rw [gramTotal, Matrix.trace_sum, Complex.re_sum, tupleMass]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (Matrix.trace_mul_comm _ _)

theorem common_reference [Nonempty D] [Nonempty I] (K : I → Matrix B E ℂ)
    (hk : ∀ i, hsSq (K i) ≤ 1) (Y Z : I → Matrix D F ℂ) :
    ∃ P : CMatrix D, P.PosDef ∧
      P.trace.re = (Fintype.card I : ℝ)^2 * (tupleMass Y + tupleMass Z + 1) ∧
      (∀ i, Y i * (Y i)ᴴ ≤ P) ∧ (∀ i, Z i * (Z i)ᴴ ≤ P) ∧
      combine K Y * (combine K Y)ᴴ ≤ (1 : CMatrix B) ⊗ₖ P ∧
      combine K Z * (combine K Z)ᴴ ≤ (1 : CMatrix B) ⊗ₖ P := by
  let r := (Fintype.card D : ℝ)⁻¹
  let a := (Fintype.card I : ℝ)^2
  let R := gramTotal Y + gramTotal Z + r • (1 : CMatrix D)
  have hr : 0 < r := by unfold r; positivity
  have ha : 1 ≤ a := by
    have h : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    exact one_le_pow₀ h
  have hp := PosDef.posSemidef_add
    (nonneg_iff_posSemidef.mp (add_nonneg (gramTotal_nonneg Y) (gramTotal_nonneg Z)))
    (PosDef.one.smul hr)
  have he : R ≤ a • R := le_smul_of_one_le_left hp.posSemidef.nonneg ha
  have hh : gramTotal Y + gramTotal Z ≤ R := le_add_of_nonneg_right
    (smul_nonneg hr.le zero_le_one)
  have hy (i : I) : Y i * (Y i)ᴴ ≤ R := (gramTotal_contains Y i).trans
    ((le_add_of_nonneg_right (gramTotal_nonneg Z)).trans hh)
  have hz (i : I) : Z i * (Z i)ᴴ ≤ R := (gramTotal_contains Z i).trans
    ((le_add_of_nonneg_left (gramTotal_nonneg Y)).trans hh)
  refine ⟨a • R, hp.smul (zero_lt_one.trans_le ha), ?_, fun i => (hy i).trans he,
    fun i => (hz i).trans he, combine_gram_le K Y hk hy, combine_gram_le K Z hk hz⟩
  have hn : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp only [R, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Matrix.trace_add,
    Complex.add_re, gramTotal_trace, Matrix.trace_one, Complex.natCast_re]
  rw [show r * ↑(Fintype.card D) = 1 from inv_mul_cancel₀ hn]

end StrongAdditivity
