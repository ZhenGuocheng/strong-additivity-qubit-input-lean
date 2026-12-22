import StrongAdditivity.PencilMaximum
import StrongAdditivity.BlockAdjoint

/-! # Real boundary data for Hermitian dilations and positive direct sums -/

noncomputable section
namespace StrongAdditivity.Reflection
open QIT Matrix
open scoped MatrixOrder ComplexOrder
variable {A B D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem lift_real (x : ℝ) : 2 * liftE 0 x = phi (x^2) := by
  rw [liftE,ite_eq_left (by simp),up_re,phi,Real.log_pow]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,zero_sub,norm_neg,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Real.log_abs,Nat.cast_ofNat]
  ring

theorem spec_g {X : CMatrix A} (h : X.IsHermitian) :
    g X = spectralSum X (fun u => phi u.re) := by
  rw [g_spectral h,spectral_h h]
  rfl

theorem lift_hermitian {X : CMatrix A} (h : X.IsHermitian) :
    2 * liftTrace 0 X = G X := by
  rw [G,spec_g (posSemidef_self_mul_conjTranspose X).isHermitian,h.eq,← sq]
  have he : (X^2).charpoly.roots = X.charpoly.roots.map (fun z => z^2) := by
    have ht := poly_spectrum X (Polynomial.X^2)
    rw [map_pow,Polynomial.aeval_X] at ht
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using ht
  rw [liftTrace,abs_zero,spectral_h h,Finset.mul_sum,spectralSum,he,Multiset.map_map]
  change _ = spectralSum X (fun z => phi (z^2).re)
  rw [spectral_h h]
  simp only [lift_real,← Complex.ofReal_pow,Complex.ofReal_re]

theorem g_pair {X : CMatrix A} {Y : CMatrix B} (h : X.IsHermitian) (g' : Y.IsHermitian) :
    g (fromBlocks X 0 0 Y) = g X + g Y := by
  have hm : (fromBlocks X 0 0 Y).IsHermitian := by
    rw [IsHermitian,fromBlocks_conjTranspose,h.eq,g'.eq,conjTranspose_zero,conjTranspose_zero]
  rw [spec_g hm,spec_g h,spec_g g']
  simp only [spectralSum,charpoly_fromBlocks_zero₁₂,Polynomial.roots_mul
    (mul_ne_zero X.charpoly_monic.ne_zero Y.charpoly_monic.ne_zero),Multiset.map_add,Multiset.sum_add]

def joinMat (X : Matrix A B ℂ) (Y : Matrix D E ℂ) := fromBlocks X 0 0 Y

omit [DecidableEq B] [DecidableEq E] in
theorem G_join (X : Matrix A B ℂ) (Y : Matrix D E ℂ) :
    G (joinMat X Y) = G X + G Y := by
  simp only [joinMat,G,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  exact g_pair (posSemidef_self_mul_conjTranspose X).isHermitian
    (posSemidef_self_mul_conjTranspose Y).isHermitian

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E] in
theorem sq_join (X : Matrix A B ℂ) (Y : Matrix D E ℂ) :
    hsSq (joinMat X Y) = hsSq X + hsSq Y := by
  simp [hsSq_sum,joinMat,Fintype.sum_sum_type]

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  [Fintype A] [Fintype B] [Fintype D] [Fintype E] in
theorem join_line (X X' : Matrix A B ℂ) (Y Y' : Matrix D E ℂ) (t : ℝ) :
    joinMat X Y + t • joinMat X' Y' = joinMat (X + t • X') (Y + t • Y') := by
  simp only [joinMat,fromBlocks_smul,fromBlocks_add,smul_zero,add_zero]

theorem join_pos {X : CMatrix A} {Y : CMatrix B} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (joinMat X Y).PosSemidef := by
  have ux := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have uy := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  simpa [joinMat,fromBlocks_conjTranspose,fromBlocks_multiply,ux.eq,uy.eq,
    CFC.sqrt_mul_sqrt_self _ hx.nonneg,CFC.sqrt_mul_sqrt_self _ hy.nonneg] using
    posSemidef_conjTranspose_mul_self (joinMat (CFC.sqrt X) (CFC.sqrt Y))

def dil (X : Matrix A B ℂ) := fromBlocks 0 X Xᴴ 0

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem dil_herm (X : Matrix A B ℂ) : (dil X).IsHermitian := by
  simp [IsHermitian,dil,fromBlocks_conjTranspose]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem dil_line (X Y : Matrix A B ℂ) (t : ℝ) :
    dil X + t • dil Y = dil (X + t • Y) := by
  simp [dil,fromBlocks_smul,fromBlocks_add]

theorem G_dil (X : Matrix A B ℂ) : G (dil X) = 2 * G X := by
  have h : dil X * (dil X)ᴴ = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * Xᴴᴴ) := by
    simp [dil,fromBlocks_conjTranspose,fromBlocks_multiply]
  rw [G,h,g_pair (posSemidef_self_mul_conjTranspose X).isHermitian
    (posSemidef_self_mul_conjTranspose Xᴴ).isHermitian]
  change G X + G Xᴴ = _
  rw [G_adj,two_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem sq_dil (X : Matrix A B ℂ) : hsSq (dil X) = 2 * hsSq X := by
  rw [hsSq_sum,hsSq_sum,two_mul]
  simp [dil,Fintype.sum_sum_type]
  exact Finset.sum_comm

end StrongAdditivity.Reflection
