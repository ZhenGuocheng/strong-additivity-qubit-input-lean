import StrongAdditivity.MomentIntegral
import StrongAdditivity.LogResidual
import StrongAdditivity.GramEnvelope

/-! # Stability of the logarithmic difference on relatively bounded directions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

variable {V Z T : Matrix D F ℂ} {r t : ℝ}

omit [DecidableEq D] [DecidableEq F] in
theorem left_gram_sub (hz : Z * Zᴴ ≤ r • (V * Vᴴ)) (ht : T * Tᴴ ≤ r • (V * Vᴴ)) :
    (Z-T) * (Z-T)ᴴ ≤ (4*r) • (V * Vᴴ) := by
  rw [sub_eq_add_neg]
  apply (gram_sum_le Z (-T)).trans
  rw [conjTranspose_neg, Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  apply (smul_le_smul_of_nonneg_left (add_le_add hz ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← add_smul,smul_smul,show 2*(r+r) = 4*r by ring]

omit [DecidableEq D] [DecidableEq F] in
theorem RelativeGram.sub (hz : RelativeGram V Z r) (ht : RelativeGram V T r) :
    RelativeGram V (Z-T) (4*r) := by
  refine ⟨left_gram_sub hz.left ht.left,?_⟩
  simpa only [conjTranspose_sub,conjTranspose_conjTranspose] using
    left_gram_sub hz.adj.left ht.adj.left

theorem logDiff_sub (V Z T : Matrix D F ℂ) :
    logDiff V (Z-T) = logDiff V Z - logDiff V T := by
  simp only [logDiff,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem logDiff_mass (h : RelativeGram V Z r) (hr : 0 < r) :
    hsSq (logDiff V Z) ≤ 16 * r * hsSq V := by
  obtain ⟨s⟩ := svd_exists V
  have he (z : ℝ) : z^2 ≤ 8 * Real.exp |z| :=
    (sq_le_exp_half z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg z])) (by norm_num))
  rw [← s.moment_second h]
  apply (s.moment_mono Z he).trans
  rw [s.moment_scale]
  linarith only [s.moment_abs_exp h hr]

theorem logDiff_small (h : RelativeGram V Z r) (hr : 0 < r)
    (ht : 0 < t) (hz : HS Z ≤ t) :
    hsSq (logDiff V Z) ≤ 4*t * (1 + 2*r*hsSq V) := by
  obtain ⟨s⟩ := svd_exists V
  have he (z : ℝ) : t * z^2 ≤ 4 * (1 + t^2 * Real.exp |z|) := by
    apply (mul_le_mul_of_nonneg_left (sq_le_exp_half z) ht.le).trans
    rw [show Real.exp |z| = Real.exp (|z|/2)^2 by rw [sq,← Real.exp_add,add_halves]]
    nlinarith only [sq_nonneg (1 - t * Real.exp (|z|/2))]
  have hh := s.moment_mono Z he
  rw [s.moment_scale,s.moment_second h,s.moment_scale,s.moment_add,
    s.moment_const h,s.moment_scale] at hh
  apply le_of_mul_le_mul_left _ ht
  have hm : hsSq Z ≤ t^2 := by rw [← HS_sq]; exact pow_le_pow_left₀ (HS_nonneg _) hz 2
  linarith only [hh,hm,mul_le_mul_of_nonneg_left (s.moment_abs_exp h hr) (sq_nonneg t)]

end StrongAdditivity
