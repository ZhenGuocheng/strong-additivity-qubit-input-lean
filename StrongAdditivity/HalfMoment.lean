import StrongAdditivity.HalfKernel
import StrongAdditivity.MomentIntegral
import StrongAdditivity.LogDirection

/-! # Half-exponential moments of a small perturbation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder

theorem RelativeGram.relax {D F : Type} [Fintype D] [Fintype F] {r c : ℝ}
    {V Z : Matrix D F ℂ} (h : RelativeGram V Z r) (hr : r ≤ c) : RelativeGram V Z c :=
  ⟨h.left.trans (smul_le_smul_of_nonneg_right hr (posSemidef_self_mul_conjTranspose _).nonneg),
   h.right.trans (smul_le_smul_of_nonneg_right hr (posSemidef_conjTranspose_mul_self _).nonneg)⟩

namespace SVDBasis
open MeasureTheory
open scoped MatrixOrder ComplexOrder
variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z T : Matrix D F ℂ} {p r R : ℝ} (s : SVDBasis V)

def halfWeight (z : ℝ) := Real.exp (|z|/2)

theorem half_regular (hg : RelativeGram V Z r) (hr : 0 < r) :
    s.moment Z halfWeight ≤ 2*r * hsSq V := by
  apply le_trans _ (s.moment_abs_exp hg hr)
  exact s.moment_mono Z fun z => Real.exp_le_exp.mpr (half_le_self (abs_nonneg z))

theorem half_interpolation (hg : RelativeGram V Z r) (hr : 0 < r)
    {a : ℝ} (ha : 0 < a) :
    s.moment Z halfWeight ≤ (a⁻¹ * hsSq Z + a * (2*r * hsSq V))/2 := by
  have h (z : ℝ) : 2 * halfWeight z ≤ a⁻¹ + a * Real.exp |z| := by
    have he : Real.exp |z| = halfWeight z ^ 2 := by
      rw [halfWeight,sq,← Real.exp_add,add_halves]
    rw [he]
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (a * halfWeight z - 1),mul_inv_cancel₀ ha.ne']
  have hm := s.moment_mono Z h
  rw [s.moment_scale,s.moment_add,s.moment_const hg,s.moment_scale] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left (s.moment_abs_exp hg hr) ha.le]

theorem half_error {n : ℕ} (hg : RelativeGram V Z (4*(r/p^128))) (hr : 0 < r) (hp : 0 < p)
    (hv : hsSq V ≤ 2) (hz : hsSq Z ≤ (√(n:ℝ)*p^128)^2) :
    s.moment Z halfWeight ≤ ((n:ℝ)+8*r)*p^64 := by
  have h := s.half_interpolation hg (by positivity) (pow_pos hp 192)
  apply h.trans
  have h₁ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (p^192)⁻¹)
  have h₂ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * (4 * (r / p^128)))
  apply le_trans (div_le_div_of_nonneg_right (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p^192))) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem moment_change (Z T : Matrix D F ℂ) {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    s.moment Z f ≤ 2*(s.moment T f + s.moment (Z-T) f) := by
  have he : s.coord (Z-T) = s.coord Z - s.coord T := by
    rw [coord,coord,coord,Matrix.mul_sub,Matrix.sub_mul]
  simp only [moment,he,Matrix.sub_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hf _)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith only [sq_nonneg ((s.coord Z i j).re - 2*(s.coord T i j).re),
    sq_nonneg ((s.coord Z i j).im - 2*(s.coord T i j).im)]

theorem half_relative {n : ℕ} (hg : RelativeGram V Z (r/p^128)) (ht : RelativeGram V T r)
    (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1) (hv : hsSq V ≤ 2) (hz : hsSq (Z-T) ≤ (√(n:ℝ)*p^128)^2) :
    s.moment Z halfWeight ≤ 2*(n:ℝ)+24*r ∧
    hsSq (logDiff V (Z-T)) ≤ 8*((n:ℝ)+8*r)*p^64 := by
  have he := hg.sub (ht.relax (le_div_self hr.le (pow_pos hp 128) (pow_le_one₀ hp.le hp')))
  have h := s.half_error he hr hp hv hz
  constructor
  · have hn := s.moment_change Z T (f := halfWeight) (fun _ => (Real.exp_pos _).le)
    have hm := (s.half_regular ht hr).trans (mul_le_mul_of_nonneg_left hv (by positivity))
    have ha := h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hp'))
    linarith only [hn,ha,hm]
  rw [← s.moment_second he]
  have hm := s.moment_mono (Z-T) sq_le_exp_half
  rw [s.moment_scale] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (mul_assoc _ _ _).symm)

end SVDBasis

end StrongAdditivity
