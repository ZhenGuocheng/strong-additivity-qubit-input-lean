import StrongAdditivity.LogFrequency
import StrongAdditivity.RelativeRows

/-! # Exponential moments of the spectral difference -/

noncomputable section
namespace StrongAdditivity.SVDBasis
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r : ℝ} (s : SVDBasis V)

theorem moment_nonneg (Z : Matrix D F ℂ) {f : ℝ → ℝ} (h : ∀ z, 0 ≤ f z) :
    0 ≤ s.moment Z f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (h _) (Complex.normSq_nonneg _)

theorem moment_mono (Z : Matrix D F ℂ) {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) :
    s.moment Z f ≤ s.moment Z g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (h _) (Complex.normSq_nonneg _)

theorem moment_add (Z : Matrix D F ℂ) (f g : ℝ → ℝ) :
    s.moment Z (fun z => f z + g z) = s.moment Z f + s.moment Z g := by
  simp only [moment,add_mul,Finset.sum_add_distrib]

theorem moment_scale (Z : Matrix D F ℂ) (f : ℝ → ℝ) (a : ℝ) :
    s.moment Z (fun z => a * f z) = a * s.moment Z f := by
  simp only [moment,mul_assoc,Finset.mul_sum]

theorem moment_exp (hg : RelativeGram V Z r) (hr : 0 < r) :
    s.moment Z Real.exp ≤ r * hsSq V := by
  rw [s.trace_vals]
  exact positive_moment_bound s.vals_pos hr (s.right_compress hg)

theorem moment_neg_exp (hg : RelativeGram V Z r) (hr : 0 < r) :
    s.moment Z (fun z => Real.exp (-z)) ≤ r * hsSq V := by
  have he : (s.coord Z)ᴴᴴ * (s.coord Z)ᴴ ≤ r • realDiag s.vals := by
    rw [conjTranspose_conjTranspose]
    exact s.left_compress hg
  have h := positive_moment_bound s.vals_pos hr he
  rw [s.trace_vals,moment,Finset.sum_comm]
  simpa only [freq,neg_sub,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj] using h

theorem moment_abs_exp (hg : RelativeGram V Z r) (hr : 0 < r) :
    s.moment Z (fun z => Real.exp |z|) ≤ 2 * r * hsSq V := by
  apply le_trans (s.moment_mono Z (g := fun z => Real.exp z + Real.exp (-z)) ?_)
  · rw [s.moment_add]
    linarith only [s.moment_exp hg hr,s.moment_neg_exp hg hr]
  intro z
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end StrongAdditivity.SVDBasis
