import StrongAdditivity.BinaryPolar
import StrongAdditivity.CommonPencil
import StrongAdditivity.PriceQuadratic

/-! # A common positive pencil for all five amplitudes -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

open Reflection

variable {A : Type} [Fintype A] [DecidableEq A]

def parts (P : Cell → BasisU A) (T : Grid A) :=
  joinMat (Matrix.blockDiagonal (fun p => cell T.1 p * (P p : CMatrix A))) T.2

theorem block_pos (M : Cell → CMatrix A) (h : ∀ p, (M p).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  have hm (p : Cell) := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M p))).isHermitian.eq
  have he (p : Cell) := CFC.sqrt_mul_sqrt_self (M p) (h p).nonneg
  simpa only [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,hm,he] using
    posSemidef_conjTranspose_mul_self (Matrix.blockDiagonal fun p => CFC.sqrt (M p))

theorem Aligned.parts_pos {T : Grid A} {P : Cell → BasisU A} (h : Aligned T P) :
    (parts P T).PosSemidef := join_pos (block_pos _ h.pos) h.aux

omit [DecidableEq A] in
theorem sq_blocks (M : Cell → CMatrix A) :
    hsSq (Matrix.blockDiagonal M) = ∑ p, hsSq (M p) := by
  simp only [hsSq,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,
    Matrix.trace_blockDiagonal,Complex.re_sum]

theorem parts_sq (P : Cell → BasisU A) (T : Grid A) : hsSq (parts P T) = size T := by
  simp only [parts,sq_join,sq_blocks,right_sq,cells_sq,size]

theorem parts_G (P : Cell → BasisU A) (T : Grid A) : G (parts P T) = localG T := by
  have he (p : Cell) := G_right (cell T.1 p) (P p : CMatrix A) (P p).2.2
  simp only [parts,G_join,G_blockDiagonal,he,localG]

theorem parts_line (P : Cell → BasisU A) (T S : Grid A) (t : ℝ) :
    parts P (T + t • S) = parts P T + t • parts P S := by
  unfold parts
  rw [join_line,← Matrix.blockDiagonal_smul,← Matrix.blockDiagonal_add]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,cell_line,
    Matrix.add_mul,Matrix.smul_mul]
  rfl

theorem opt_line {u : Price} {c : ℝ} {T S : Grid A} {P : Cell → BasisU A}
    (hu : Upper u c A) (ht : Optimal u c T) (ha : Aligned T P) (hb : Aligned S P) :
    CommonLine (wide T) (wide S) (parts P T) (parts P S)
      (u.quota c T) (u.quota c (T+S) - u.quota c T - u.quota c S) (u.quota c S) := by
  refine ⟨ha.parts_pos,hb.parts_pos,by rw [wide_sq,parts_sq],by rw [wide_sq,parts_sq],?_,?_,?_⟩
  · have he := (wide_sq (T + (1 : ℝ) • S)).trans (parts_sq P _).symm
    rw [wide_line,parts_line,one_smul,one_smul] at he
    exact he
  · rw [parts_G]
    exact optimal_iff.mp ht
  · intro t
    rw [← wide_line,← parts_line,parts_G,← Price.quota_line]
    exact hu.limit _

theorem optimal_add {u : Price} {c : ℝ} {T S : Grid A} {P : Cell → BasisU A}
    (hu : Upper u c A) (ht : Optimal u c T) (hs : Optimal u c S)
    (ha : Aligned T P) (hb : Aligned S P) : Optimal u c (T+S) := by
  have h := opt_line hu ht ha hb
  have h' := opt_line hu hs hb ha
  rw [add_comm S T,sub_right_comm _ (u.quota c S)] at h'
  have he := common_equality h h' 1
  rw [← wide_line,← parts_line,parts_G,← Price.quota_line,one_smul] at he
  exact optimal_iff.mpr he

theorem Aligned.add {T S : Grid A} {P : Cell → BasisU A}
    (ha : Aligned T P) (hb : Aligned S P) : Aligned (T+S) P := by
  refine ⟨ha.aux.add hb.aux,?_,ha.diag⟩
  intro p
  change ((cell T.1 p + cell S.1 p) * (P p : CMatrix A)).PosSemidef
  rw [Matrix.add_mul]
  exact (ha.pos p).add (hb.pos p)

theorem Aligned.add_ne {T S : Grid A} {P : Cell → BasisU A}
    (ha : Aligned T P) (hb : Aligned S P) (hn : T ≠ 0) : T + S ≠ 0 := by
  intro h
  have he := parts_line P T S 1
  rw [one_smul,one_smul,h] at he
  have h0 : parts P 0 = 0 := by
    have he' := parts_line P 0 0 1
    rw [one_smul,one_smul,add_zero] at he'
    exact add_left_cancel (he'.symm.trans (add_zero _).symm)
  have hle : parts P T ≤ 0 := by
    rw [h0] at he
    exact (le_add_of_nonneg_right hb.parts_pos.nonneg).trans_eq he.symm
  have heq := le_antisymm hle ha.parts_pos.nonneg
  apply hn
  apply eq_zero
  rw [← parts_sq P,heq]
  simp [hsSq]

end StrongAdditivity.Binary
