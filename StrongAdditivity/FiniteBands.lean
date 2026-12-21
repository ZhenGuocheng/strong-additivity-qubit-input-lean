import StrongAdditivity.BandTail
import StrongAdditivity.LogOrder

/-! # Finite logarithmic tests suffice in the presence of a positive lower bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T : CMatrix A} {U : BasisU A} {d : A → ℝ} {p q C : ℝ}

def logInc (X Y : CMatrix A) : CMatrix A :=
  cfc Real.log (X + Y) - cfc Real.log X

theorem logInc_nonneg (hx : X.PosDef) (he : 0 ≤ E) :
    0 ≤ logInc X E :=
  sub_nonneg.mpr (log_order hx (le_add_of_nonneg_right he))

theorem logInc_upper (hx : X.PosDef) (he : 0 ≤ E) {r : ℝ} (hr : 0 ≤ r)
    (h : E ≤ r • X) : logInc X E ≤ r • (1 : CMatrix A) := by
  have ht : X+E ≤ (1+r) • X := by
    rw [add_smul, one_smul]
    exact add_le_add le_rfl h
  have hp : 0 < 1+r := by positivity
  have hb := log_order (hx.add_posSemidef (nonneg_iff_posSemidef.mp he)) ht
  rw [log_scale hx hp] at hb
  exact (sub_le_iff_le_add.mpr hb).trans (smul_le_smul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos hp] : Real.log (1+r) ≤ r) zero_le_one)

def BandBound (T : CMatrix A) (U : BasisU A) (d : A → ℝ) (p C : ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ s : Finset A, InBand d p l s →
    cut U s * T * cut U s ≤ C • (1 : CMatrix A)

theorem band_of_finite (hx : X.PosDef) (he : 0 ≤ E)
    (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    {N : ℕ} (hN : (p/q)^N • E ≤ C • X)
    (h : BandBound T U d p C)
    (hs : ∀ k < N, (q^k)⁻¹ • logInc X (p^k • E) ≤ T) :
    BandControl X E U d p q C := by
  have hq := hp.trans hpq
  intro k l hl s hband
  change cut U s * logInc X (p^k • E) * cut U s ≤ _
  by_cases hk : k < N
  · have ht := smul_le_smul_of_nonneg_left (hs k hk) (pow_nonneg hq.le k)
    rw [smul_inv_smul₀ (pow_pos hq k).ne'] at ht
    have hb := sandwich_cut_mono U s ht
    rw [Matrix.mul_smul, Matrix.smul_mul] at hb
    refine hb.trans ?_
    rw [mul_comm C, mul_smul]
    exact smul_le_smul_of_nonneg_left (h l hl s hband) (pow_nonneg hq.le _)
  have hl' := pow_le_pow_of_le_one (div_pos hp hq).le ((div_le_one hq).mpr hpq.le)
    (le_of_not_gt hk)
  have hm := (smul_le_smul_of_nonneg_right hl' he).trans hN
  have hi := smul_le_smul_of_nonneg_left hm (pow_nonneg hq.le k)
  rw [smul_smul, div_pow, mul_div_cancel₀ _ (pow_pos hq k).ne', smul_smul, mul_comm _ C] at hi
  have hn : 0 ≤ C*q^k := by positivity
  have hv := sandwich_cut_mono U s (logInc_upper hx (smul_nonneg (pow_nonneg hp.le _) he) hn hi)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cut_idem] at hv
  exact hv.trans (smul_le_smul_of_nonneg_left (cut_mono U s) hn)

theorem choose_band_cutoff (hp : 0 < p) (hpq : p < q) (hC : 0 < C)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ N : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] (X E : CMatrix A),
      δ • (1 : CMatrix A) ≤ X → E ≤ R • (1 : CMatrix A) → (p/q)^N • E ≤ C • X := by
  have hq := hp.trans hpq
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hC hδ) hR)
    ((div_lt_one hq).mpr hpq)
  refine ⟨N,?_⟩
  intro A _ _ X E hx he
  refine le_trans (smul_le_smul_of_nonneg_left he (pow_nonneg (div_pos hp hq).le N))
    (le_trans ?_ (smul_le_smul_of_nonneg_left hx hC.le))
  rw [smul_smul, smul_smul]
  exact smul_le_smul_of_nonneg_right ((lt_div_iff₀ hR).mp hN).le zero_le_one

end StrongAdditivity
