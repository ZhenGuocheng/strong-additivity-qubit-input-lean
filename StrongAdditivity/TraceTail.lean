import StrongAdditivity.PencilGap

/-! # A discrete trace-tail recursion without differentiating spectral projections -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {D E : CMatrix A}

def excess (D E : CMatrix A) (t : ℝ) : ℝ := (t • E - D)⁺.trace.re

theorem excess_nonneg (D E : CMatrix A) (t : ℝ) : 0 ≤ excess D E t :=
  (posPart_posSemidef _).trace_nonneg.1

theorem excess_le (hd : 0 ≤ D) (he : 0 ≤ E) {t : ℝ} (ht : 0 ≤ t) :
    excess D E t ≤ t * E.trace.re := by
  have hp := smul_nonneg ht he
  have hh := (nonneg_iff_posSemidef.mp hp).isHermitian.sub
    (nonneg_iff_posSemidef.mp hd).isHermitian
  let U := hh.eigenvectorUnitary
  have h : (t • E).trace.re = t * E.trace.re := by rw [Matrix.trace_smul, Complex.smul_re]; rfl
  rw [excess, posPart_trace_re_eq_positive_eigenvalue_sum _ hh, ← h, ← expectation_sum U]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rw [← expectation_diag U i (hermitian_frame hh)]
    exact expectation_mono U i (sub_le_self _ hd)
  · exact expectation_nonneg U i hp

theorem excess_step (hd : 0 ≤ D) (he : 0 ≤ E) {p t δ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (hδ : 0 < δ)
    (hc : GreenControl D ((p*t) • E) δ) :
    (1-p) * excess D E (p*t) ≤ 4 * δ * p * excess D E t := by
  have hb := smul_nonneg (mul_pos hp ht).le he
  have hh := (nonneg_iff_posSemidef.mp hb).isHermitian.sub
    (nonneg_iff_posSemidef.mp hd).isHermitian
  have hh' := (nonneg_iff_posSemidef.mp (smul_nonneg ht.le he)).isHermitian.sub
    (nonneg_iff_posSemidef.mp hd).isHermitian
  let U := hh.eigenvectorUnitary
  let d := hh.eigenvalues
  rw [excess, excess, posPart_trace_re_eq_positive_eigenvalue_sum _ hh,
    ← expectation_sum U (t • E - D)⁺, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn := expectation_nonneg U i (CFC.posPart_nonneg (t • E - D))
  split
  next hi =>
    have h₁ : d i ≤ 4 * δ * expectation U i ((p*t) • E) :=
      green_direction hd hb hδ hc (hermitian_frame hh) i hi
    have h₂ : (1-p) * expectation U i ((p*t) • E) ≤ p * expectation U i (t • E - D)⁺ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (expectation_mono U i (self_le_positive hh')) hp.le)
      have h₃ : 0 < expectation U i ((p*t) • E - D) :=
        hi.trans_eq (expectation_diag U i (hermitian_frame hh)).symm
      simp only [expectation_sub, expectation_smul] at h₃ ⊢
      nlinarith only [mul_pos hp h₃]
    calc
      _ ≤ (1-p) * (4 * δ * expectation U i ((p*t) • E)) :=
        mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp'.le)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*δ)]
  next =>
    rw [mul_zero]
    exact mul_nonneg (by positivity) hn

end StrongAdditivity
