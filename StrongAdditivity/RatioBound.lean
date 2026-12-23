import StrongAdditivity.InverseCompression
import StrongAdditivity.FrameOrder

/-! # Two spectral ratio moments and their support -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {T : CMatrix B} {M : Matrix A B ℂ} {x : A → ℝ} {y : B → ℝ}

theorem ratio_bound (hp : 0 ≤ X) (hq : T.IsHermitian) (hx : inFrame U X = realDiag x)
    (hy : inFrame V T = realDiag y) (hm : Mᴴ*M ≤ T) :
    ∑ i, ∑ j, x i/y j * Complex.normSq (between U V M i j) ≤ X.trace.re := by
  refine le_trans (le_of_eq ?_) (trace_pinv hp hq hm)
  rw [trPair,← Matrix.mul_assoc,between_trace U V,between_adj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [between_left V hx,pinv,between_right U (frame_cfc hy _),Matrix.conjTranspose_apply]
  rw [show (x i:ℂ) * (between U V M i j * ((y j)⁻¹:ℝ)) * star (between U V M i j) =
    ((x i/y j : ℝ):ℂ) * (between U V M i j * star (between U V M i j)) by
      rw [div_eq_mul_inv,Complex.ofReal_mul]; ring]
  rw [Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem inverse_ratio_bound (hp : X.IsHermitian) (hq : 0 ≤ T)
    (hx : inFrame U X = realDiag x) (hy : inFrame V T = realDiag y) (hm : M*Mᴴ ≤ X) :
    ∑ i, ∑ j, y j/x i * Complex.normSq (between U V M i j) ≤ T.trace.re := by
  have hh := ratio_bound hq hp hy hx (M := Mᴴ) (by rwa [conjTranspose_conjTranspose])
  rw [Finset.sum_comm]
  simpa only [between_adj U V M,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.normSq_conj] using hh

theorem left_support (hx : inFrame U X = realDiag x) (hm : M*Mᴴ ≤ X) (V : BasisU B)
    {i : A} (hi : x i = 0) (j : B) : between U V M i j = 0 := by
  have hu := inFrame_mono U hm
  change between U U (M*Mᴴ) ≤ inFrame U X at hu
  rw [hx,between_mul U V,between_adj] at hu
  have hh := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).diag_nonneg (i := i)).1
  simp only [Matrix.sub_apply,realDiag,Matrix.diagonal_apply_eq,hi,Complex.ofReal_zero,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.sub_re,Complex.zero_re,Complex.re_sum,Complex.ofReal_re] at hh
  have he := Finset.single_le_sum (f := fun k => Complex.normSq (between U V M i k))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  have hz : Complex.normSq (between U V M i j) = 0 :=
    le_antisymm (he.trans (sub_nonneg.mp hh)) (Complex.normSq_nonneg _)
  simpa using hz

theorem right_support (hy : inFrame V T = realDiag y) (hm : Mᴴ*M ≤ T) (U : BasisU A)
    {j : B} (hj : y j = 0) (i : A) : between U V M i j = 0 := by
  have hh := left_support hy (M := Mᴴ) (by rwa [conjTranspose_conjTranspose]) U hj i
  rwa [between_adj U V M,Matrix.conjTranspose_apply,star_eq_zero] at hh

end StrongAdditivity.Imaginary
