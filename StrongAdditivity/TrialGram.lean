import StrongAdditivity.TwoCopy
import StrongAdditivity.GramEnvelope

/-! # Order control for the right Gram of the triangular perturbation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [Fintype F] {b h r η : ℝ}

def trialBase (V : Matrix D F ℂ) (b : ℝ) :=
  fromBlocks (Vᴴ * V) 0 0 (b^2 • (Vᴴ * V))

def trialStep (Z : Matrix D F ℂ) (h : ℝ) : Matrix (D ⊕ D) (F ⊕ F) ℂ :=
  fromBlocks 0 (h • Z) 0 0

def trialSquare (Z : Matrix D F ℂ) (h : ℝ) : CMatrix (F ⊕ F) :=
  fromBlocks 0 0 0 (h^2 • (Zᴴ * Z))

def trialDiff (V Z : Matrix D F ℂ) (h : ℝ) : CMatrix (F ⊕ F) :=
  fromBlocks 0 (h • (Vᴴ * Z)) (h • (Zᴴ * V)) (h^2 • (Zᴴ * Z))

omit [Fintype D] [Fintype F] in
theorem twoCopy_add (V Z : Matrix D F ℂ) (b h : ℝ) :
    twoCopy V Z b h = twoCopy V Z b 0 + trialStep Z h := by
  simp [twoCopy,trialStep,fromBlocks_add]

omit [Fintype F] in
theorem trial_gram (V Z : Matrix D F ℂ) (b h : ℝ) :
    (twoCopy V Z b h)ᴴ * twoCopy V Z b h = trialBase V b + trialDiff V Z h := by
  simp only [twoCopy,trialBase,trialDiff,fromBlocks_conjTranspose,conjTranspose_zero,
    conjTranspose_smul,star_trivial,fromBlocks_multiply,fromBlocks_add,Matrix.mul_zero,
    Matrix.zero_mul,smul_zero,add_zero,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← sq,add_comm]

omit [Fintype F] in
theorem trial_gram_zero (V Z : Matrix D F ℂ) (b : ℝ) :
    (twoCopy V Z b 0)ᴴ * twoCopy V Z b 0 = trialBase V b := by
  rw [trial_gram]
  simp [trialDiff]

omit [Fintype F] in
theorem step_gram (Z : Matrix D F ℂ) (h : ℝ) :
    (trialStep Z h)ᴴ * trialStep Z h = trialSquare Z h := by
  simp only [trialStep,trialSquare,fromBlocks_conjTranspose,conjTranspose_zero,
    conjTranspose_smul,star_trivial,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,smul_zero,add_zero,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← sq]

theorem block_pos {X : CMatrix D} {Y : CMatrix F} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ fromBlocks X 0 0 Y := by
  classical
  let M := fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y)
  have h := (posSemidef_self_mul_conjTranspose M).nonneg
  have ha := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hb := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  simpa only [M,fromBlocks_conjTranspose,conjTranspose_zero,ha.eq,hb.eq,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
    CFC.sqrt_mul_sqrt_self X hx, CFC.sqrt_mul_sqrt_self Y hy] using h

theorem trial_square_le {V Z : Matrix D F ℂ} (hz : Zᴴ * Z ≤ r • (Vᴴ * V))
    (hs : h^2 * r ≤ η^2 * b^2) : trialSquare Z h ≤ η^2 • trialBase V b := by
  have hv := (posSemidef_conjTranspose_mul_self V).nonneg
  have he := smul_le_smul_of_nonneg_left hz (sq_nonneg h)
  rw [smul_smul] at he
  have hp := block_pos (smul_nonneg (sq_nonneg η) hv)
    (sub_nonneg.mpr (he.trans (smul_le_smul_of_nonneg_right hs hv)))
  convert add_le_add_left hp (trialSquare Z h) using 1 <;>
    simp only [trialSquare,trialBase,fromBlocks_smul,smul_zero,smul_smul,fromBlocks_add,
      zero_add,add_zero,sub_add_cancel]

end StrongAdditivity
