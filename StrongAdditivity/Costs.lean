import StrongAdditivity.Mixture
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Hermitian tests and the classical relative entropy

On Hermitian matrices every real linear functional is a trace cost. Thus the
separation step does not require more freedom than Lemma S1(i) allows.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def charge (C M : CMatrix I) := (C * M).trace.re

omit [Fintype I] in
private theorem single_cost (L : CMatrix I →ₗ[ℝ] ℝ) (i j : I) (z : ℂ) :
    L (Matrix.single i j z) = z.re * L (Matrix.single i j 1) + z.im * L (Matrix.single i j .I) := by
  have he : Matrix.single i j z =
      z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
    rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add, Complex.real_smul,
      Complex.real_smul, mul_one, Complex.re_add_im]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private def representing (L : CMatrix I →ₗ[ℝ] ℝ) : CMatrix I :=
  Matrix.of fun i j => (L (Matrix.single j i 1) : ℂ) -
    (L (Matrix.single j i Complex.I) : ℂ) * Complex.I

private theorem charge_representing (L : CMatrix I →ₗ[ℝ] ℝ) (M : CMatrix I) :
    charge (representing L) M = L M := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [charge, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [single_cost]
  simp [representing, Complex.mul_re]
  ring

theorem hermitian_cost (L : CMatrix I →ₗ[ℝ] ℝ) :
    ∃ C : CMatrix I, C.IsHermitian ∧ ∀ M : CMatrix I, M.IsHermitian → charge C M = L M := by
  let R := representing L
  refine ⟨(2 : ℝ)⁻¹ • (R + Rᴴ), ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
  · intro M hM
    have ht : (Rᴴ * M).trace = star (R * M).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, Matrix.trace_mul_comm]
    rw [← charge_representing L M]
    unfold charge
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, ht]
    change ((2 : ℝ)⁻¹ • ((R * M).trace + star (R * M).trace)).re = (R * M).trace.re
    simp [Complex.real_smul]
    ring

/-- Cost of the diagonal of a density matrix. -/
def diagCost (d : I → ℝ) : CMatrix I →ₗ[ℝ] ℝ where
  toFun M := ∑ i, (M i i).re * d i
  map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_assoc]

def diagProb (ρ : State I) : Law I :=
  ⟨fun i => (ρ.matrix i i).re, (fun i => (show 0 ≤ ρ.matrix i i from ρ.pos.diag_nonneg).1), by
    rw [← Complex.re_sum]
    exact ρ.trace_re_eq_one⟩

theorem diagCost_apply (d : I → ℝ) (ρ : State I) :
    diagCost d ρ.matrix = ∑ i, diagProb ρ i * d i := rfl

omit [DecidableEq I] in
theorem log_ratio_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    q - p ≤ q * Real.log (q / p) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [hp.le]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  rw [Real.log_div hp.ne' hq.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hq.ne', mul_one] at h
  rw [Real.log_div hq.ne' hp.ne']
  linarith

/-- We use this expression for a strictly positive reference law `p`. -/
def divergence {J : Type} [Fintype J] (q p : Law J) := ∑ i, q i * Real.log (q i / p i)

def shannon {J : Type} [Fintype J] (p : Law J) := -∑ i, p i * Real.log (p i)

omit [DecidableEq I] in
theorem divergence_nonneg (q p : Law I) (hp : ∀ i, 0 < p i) : 0 ≤ divergence q p := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => log_ratio_bound (hp i) (q.nonneg i))
  rwa [Finset.sum_sub_distrib, q.sum, p.sum, sub_self] at h

omit [DecidableEq I] in
theorem divergence_identity (q p : Law I) (hp : ∀ i, 0 < p i) :
    divergence q p = -shannon q - ∑ i, q i * Real.log (p i) := by
  rw [divergence, shannon, neg_neg, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases (q.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [Real.log_div hi.ne' (hp i).ne', mul_sub]

end StrongAdditivity
