import StrongAdditivity.SVDGrams

/-! # Row bounds for frequency weights -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X W : CMatrix A} {x : A → ℝ} {r : ℝ}

theorem square_bound (hx : X.IsHermitian) (hr : 0 < r) (he : X*X ≤ r • X) :
    X ≤ r • (1 : CMatrix A) := by
  have h := (posSemidef_self_mul_conjTranspose (r • (1 : CMatrix A) - X)).nonneg
  rw [conjTranspose_sub,hx.eq,conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at h
  apply (smul_le_smul_iff_of_pos_left hr).mp
  exact sub_nonneg.mp (by
    convert add_nonneg h (sub_nonneg.mpr he) using 1
    abel)

theorem inverse_gram_bound (hx : ∀ i, 0 < x i) (hr : 0 < r)
    (h : Wᴴ * W ≤ r • realDiag x) :
    W * realDiag (fun i => (x i)⁻¹) * Wᴴ ≤ r • (1 : CMatrix A) := by
  let P := realDiag (fun i => (x i)⁻¹)
  have hp : Pᴴ = P := realDiag_adjoint _
  have he : P * realDiag x = 1 := realDiag_inv x hx
  have hs : (W*P*Wᴴ).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hp,
      Matrix.mul_assoc]
  apply square_bound hs hr
  have hb := conj_mono' h (W*P)
  rw [Matrix.conjTranspose_mul,hp, Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_assoc W P (realDiag x),
    he, Matrix.mul_one,← Matrix.mul_assoc W P] at hb
  simpa only [Matrix.mul_assoc] using hb

theorem row_inverse_bound (hx : ∀ i, 0 < x i) (hr : 0 < r) (h : Wᴴ * W ≤ r • realDiag x)
    (i : A) : ∑ j, (x j)⁻¹ * Complex.normSq (W i j) ≤ r := by
  have hh := inverse_gram_bound hx hr h
  have he := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).diag_nonneg (i := i)).1
  rw [Matrix.sub_apply,Complex.sub_re,Complex.zero_re,sub_nonneg,Matrix.smul_apply,
    Complex.smul_re, Matrix.one_apply_eq,Complex.one_re,smul_eq_mul,mul_one,
    Matrix.mul_apply,Complex.re_sum] at he
  apply le_trans _ he
  exact Finset.sum_le_sum fun j _ => by
    rw [realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (W i j),
      mul_assoc,Complex.star_def,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem positive_moment_bound (hx : ∀ i, 0 < x i) (hr : 0 < r) (h : Wᴴ * W ≤ r • realDiag x) :
    ∑ i, ∑ j, Real.exp (Real.log (x i) - Real.log (x j)) * Complex.normSq (W i j) ≤
      r * ∑ i, x i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (row_inverse_bound hx hr h i) (hx i).le
  rw [Finset.mul_sum,mul_comm (x i) r] at hh
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hh
  rw [Real.exp_sub,Real.exp_log (hx i), Real.exp_log (hx j),div_eq_mul_inv,mul_assoc]

end StrongAdditivity
