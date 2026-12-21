import StrongAdditivity.BandQuadratic
import StrongAdditivity.FiniteBands

/-! # From the second variation inequality to a logarithmic band bound -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X T : CMatrix A} {U : BasisU A} {d : A → ℝ} {p b : ℝ}

/-- The inequality tested on Hermitian phase directions. -/
def PhaseBound (X T : CMatrix A) (b : ℝ) :=
  ∀ P : CMatrix A, P.IsHermitian →
    trPair T (P * X * P) ≤ b * (P * X * P).trace.re +
      trPair T (phaseComm X P * X⁻¹ * phaseComm X P)

theorem PhaseBound.band (h : PhaseBound X T b) (hx : X.PosDef) (ht : 0 ≤ T)
    (he : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) (hp : 2/3 ≤ p) (hb : 0 ≤ b) :
    BandBound T U d p (2*b) := by
  intro l hl s hs
  apply compression_test (cut_adjoint U s) (cut_idem U s)
    (nonneg_iff_posSemidef.mp ht).isHermitian (by positivity)
  intro t ht' hu P hf hi hr hc htest
  have h₁ := quadratic_loss hx he hd hp hl hs hf hc ht ht'.le hu
  rw [hsSq, hf.eq, hi, hr, mul_one] at h₁
  obtain ⟨h₂,h₃⟩ := supported_band he (fun _ hj => hs.narrow hp hl hj) hc hf
  rw [hi] at h₂ h₃
  have h₄ := trace_mono_re h₃
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hr, mul_one] at h₄
  have h₅ := trPair_mono ht h₂
  rw [trPair_smul, htest] at h₅
  have h₆ := (h₅.trans (h P hf)).trans (add_le_add (mul_le_mul_of_nonneg_left h₄ hb) h₁)
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem rapid_of_phase (hp : 2/3 ≤ p) (hp' : p < 1) {q : ℝ} (hpq : p < q)
    (hq' : q < 1) (hb : 0 < b) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (X E T : CMatrix A),
      X.PosDef → 0 ≤ E → 0 ≤ T → PhaseBound X T b →
      ∀ N : ℕ, (p/q)^N • E ≤ (2*b) • X →
      (∀ k < N, (q^k)⁻¹ • logInc X (p^k • E) ≤ T) →
      ∀ n : ℕ, excess X E (p^n) ≤ B * r^n * E.trace.re := by
  have hp₀ : 0 < p := by linarith
  have hc : 0 < 2*b := by positivity
  obtain ⟨B,hB,h⟩ := rapid_of_band (by linarith : 1/2 ≤ p) hp' (hp₀.trans hpq) hq' hc hr
  refine ⟨B,hB,?_⟩
  intro A _ _ X E T hx he ht hf N hN hs
  have h₁ := hermitian_frame hx.isHermitian
  have h₂ := hf.band hx ht h₁ hx.eigenvalues_pos hp hb.le
  exact h A X E _ _ hx he h₁ hx.eigenvalues_pos (band_of_finite hx he hp₀ hpq hc.le hN h₂ hs)

end StrongAdditivity
