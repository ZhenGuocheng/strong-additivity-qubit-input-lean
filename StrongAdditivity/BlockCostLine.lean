import StrongAdditivity.BlockVariation
import StrongAdditivity.Rectangular

/-! # Hermitian costs along lines in the block variables -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {I D F : Type} [Fintype I] [Fintype D] [Fintype F]

def costPair (C : CMatrix I) (Y Z : I → Matrix D F ℂ) :=
  (∑ i, ∑ j, C i j * hsInner (Y i) (Z j)).re

theorem hsInner_adj (X Y : Matrix D F ℂ) :
    hsInner Xᴴ Yᴴ = hsInner Y X := by
  rw [hsInner,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm,hsInner]

theorem hsInner_conj (X Y : Matrix D F ℂ) :
    star (hsInner X Y) = hsInner Y X := by
  rw [hsInner,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hsInner]

theorem costPair_symm {C : CMatrix I} (hc : C.IsHermitian) (Y Z : I → Matrix D F ℂ) :
    costPair C Y Z = costPair C Z Y := by
  have hh (i j) : star (C i j) = C j i := congrArg (fun P => P j i) hc.eq
  unfold costPair
  conv_lhs => rw [← Complex.conj_re]
  simp only [← Complex.star_def,star_sum,star_mul,hh,hsInner_conj]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem costPair_add (C : CMatrix I) (X Y Z : I → Matrix D F ℂ) :
    costPair C X (Y+Z) = costPair C X Y + costPair C X Z := by
  simp only [costPair,Pi.add_apply,hsInner,Matrix.mul_add,Matrix.trace_add,mul_add,
    Finset.sum_add_distrib,Complex.add_re]

theorem costPair_smul (C : CMatrix I) (X Y : I → Matrix D F ℂ) (t : ℝ) :
    costPair C X (t • Y) = t * costPair C X Y := by
  simp only [costPair,Pi.smul_apply,hsInner,Matrix.mul_smul,Matrix.trace_smul,
    mul_smul_comm,← Finset.smul_sum,Complex.smul_re,smul_eq_mul]

theorem blockCost_step {C : CMatrix I} (hc : C.IsHermitian) (X Y : I → Matrix D F ℂ) (t : ℝ) :
    (blockCost C (X + t • Y)).re =
      (blockCost C X).re + 2*t*costPair C X Y + t^2 * (blockCost C Y).re := by
  change costPair C _ _ = costPair C X X + 2*t*costPair C X Y + t^2 * costPair C Y Y
  rw [costPair_add, costPair_smul, costPair_symm hc _ X,costPair_symm hc (X + _) Y,
    costPair_add,costPair_smul,costPair_add,costPair_smul,costPair_symm hc Y X]
  ring

variable [DecidableEq I]

theorem blockCost_single (C : CMatrix I) (i : I) (W : Matrix D F ℂ) :
    (blockCost C (Pi.single i W)).re = (C i i).re * hsSq W := by
  have h : blockCost C (Pi.single i W) = C i i * hsInner W W := by
    unfold blockCost
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj,hsInner]
      · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj,hsInner]
    · simp
  have he : hsInner W W = (hsSq W : ℂ) := by
    have hh := hsInner_conj W W
    rw [Complex.star_def] at hh
    rw [hsSq,Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp hh).symm
  rw [h,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

omit [Fintype D] [Fintype F] in
theorem combine_single {B E : Type} (K : I → Matrix B E ℂ) (i : I) (W : Matrix D F ℂ) :
    combine K (Pi.single i W) = (K i).kronecker W := by
  rw [combine,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,Matrix.kronecker]
  · simp

theorem change_sum {R : Type} [AddCommGroup R] (i : I) (f g : I → R)
    (h : ∀ j, j ≠ i → g j = f j) : ∑ j, g j = ∑ j, f j + (g i - f i) := by
  have hi := Finset.mem_univ i
  have he : ∑ j ∈ Finset.univ.erase i, g j = ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
  rw [← Finset.sum_erase_add _ g hi,← Finset.sum_erase_add _ f hi,he]
  abel

end StrongAdditivity
