import StrongAdditivity.BandResolvent

/-! # Bounds above and below the shift of a resolvent -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T : CMatrix A} {U : BasisU A} {d : A → ℝ}
    {p q C l z : ℝ} {s : Finset A}

def InBand (d : A → ℝ) (p l : ℝ) (s : Finset A) :=
  ∀ i ∈ s, l ≤ d i ∧ p * d i ≤ l

/-- Local logarithm control for all geometric scales and bands. -/
def BandControl (X E : CMatrix A) (U : BasisU A) (d : A → ℝ) (p q C : ℝ) :=
  ∀ (k : ℕ) (l : ℝ), 0 < l → ∀ s : Finset A, InBand d p l s →
    cut U s * (cfc Real.log (X + p^k • E) - cfc Real.log X) * cut U s ≤
      (C*q^k) • (1 : CMatrix A)

theorem compress_from_middle (hx : 0 ≤ X) (he : inFrame U X = realDiag d)
    (hz : 0 < z) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hs : ∀ i ∈ s, r ≤ d i + z)
    (h : cut U s * middle X T z * cut U s ≤ b • (1 : CMatrix A)) :
    cut U s * (z • greenGap X T z) * cut U s ≤ (z * (b * (r⁻¹)^2)) • (1 : CMatrix A) := by
  let P := cut U s
  let R := green X z
  have hc : P * R = R * P := cut_green_comm hx he s hz
  have hr' : Rᴴ = R := (green_pd hx hz).isHermitian.eq
  have h₁ := sandwich_cut_mono U s h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cut_idem, Matrix.mul_assoc, cut_idem,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, cut_idem] at h₁
  have h₂ := conj_mono h₁ R
  rw [hr', Matrix.mul_smul, Matrix.smul_mul] at h₂
  have h₃ := (cut_green_square hx he hr hs hz).trans
    (smul_le_smul_of_nonneg_left (cut_mono U s) (sq_nonneg _))
  rw [Matrix.mul_smul, Matrix.smul_mul, green_middle hx T hz, mul_smul]
  apply smul_le_smul_of_nonneg_left _ hz.le
  rw [mul_smul]
  refine le_trans ?_ (h₂.trans (smul_le_smul_of_nonneg_left h₃ hb))
  change P * (R * middle X T z * R) * P ≤ R * (P * middle X T z * P) * R
  apply le_of_eq
  simp only [← Matrix.mul_assoc]
  rw [hc, Matrix.mul_assoc _ P R, hc, ← Matrix.mul_assoc]

theorem BandControl.middle_bound (h : BandControl X E U d p q C) (hx : X.PosDef) (ht : 0 ≤ E)
    (he : inFrame U X = realDiag d) (hp : 1/2 ≤ p) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (k : ℕ) (hl : 0 < l) (hs : InBand d p l s) :
    cut U s * middle X (p^k • E) l * cut U s ≤ (32 * (C*q^k) * l) • (1 : CMatrix A) := by
  have hp' : 0 < p := by linarith
  apply middle_compressed_le hx (smul_nonneg (pow_nonneg hp'.le _) ht) he hl _
    (by positivity) (h k l hl s hs)
  intro i hi
  have hh := hs i hi
  nlinarith [hh.1, hh.2]

theorem BandControl.above (h : BandControl X E U d p q C) (hx : X.PosDef) (ht : 0 ≤ E)
    (he : inFrame U X = realDiag d) (hp : 1/2 ≤ p) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (k : ℕ) (hz : 0 < z) (hl : z ≤ l) (hs : InBand d p l s) :
    cut U s * (z • greenGap X (p^k • E) z) * cut U s ≤
      (32 * (C*q^k) * (z/l)) • (1 : CMatrix A) := by
  have hp' : 0 < p := by linarith
  have hl' := hz.trans_le hl
  have hb := (sandwich_cut_mono U s (middle_mono hx.posSemidef.nonneg
    (smul_nonneg (pow_nonneg hp'.le k) ht) hz hl)).trans (h.middle_bound hx ht he hp hq hC k hl' hs)
  have hm := compress_from_middle hx.posSemidef.nonneg he hz (by positivity) hl'
    (fun i hi => (hs i hi).1.trans (le_add_of_nonneg_right hz.le)) hb
  convert hm using 2
  field_simp

theorem middle_dilate (hx : 0 ≤ X) (ht : 0 ≤ E) (hp : 0 < p) (hp' : p < 1)
    (k j : ℕ) (hz : 0 < z) :
    middle X (p^k • E) z ≤ (p^j)⁻¹ • middle X (p^(j+k) • E) (p^j*z) := by
  have hv := pow_pos hp j
  have hr := (one_le_inv₀ hv).mpr (pow_le_one₀ hp.le hp'.le)
  have hm := middle_scale hx
    (smul_nonneg (pow_nonneg hp.le (j+k)) ht) (mul_pos hv hz) hr
  have ha : (p^j)⁻¹ • (p^(j+k) • E) = p^k • E := by
    rw [pow_add, mul_smul, inv_smul_smul₀ hv.ne']
  rw [inv_mul_cancel_left₀ hv.ne', ha] at hm
  exact hm

theorem BandControl.below (h : BandControl X E U d p q C) (hx : X.PosDef) (ht : 0 ≤ E)
    (he : inFrame U X = realDiag d) (hp : 1/2 ≤ p) (hp' : p < 1) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (k j : ℕ) (hz : 0 < z) (hs : InBand d p (p^j*z) s) :
    cut U s * (z • greenGap X (p^k • E) z) * cut U s ≤
      (32 * (C*q^k) * q^j) • (1 : CMatrix A) := by
  have hp₀ : 0 < p := by linarith
  have hv := pow_pos hp₀ j
  have hm := middle_dilate hx.posSemidef.nonneg ht hp₀ hp' k j hz
  have hb := sandwich_cut_mono U s hm
  rw [Matrix.mul_smul, Matrix.smul_mul] at hb
  have hu := hb.trans (smul_le_smul_of_nonneg_left
    (h.middle_bound hx ht he hp hq hC (j+k) (mul_pos hv hz) hs) (inv_nonneg.mpr hv.le))
  rw [smul_smul] at hu
  have hl (i : A) (hi : i ∈ s) : z ≤ d i + z :=
    le_add_of_nonneg_left ((mul_pos hv hz).le.trans (hs i hi).1)
  have hb' := compress_from_middle hx.posSemidef.nonneg he hz (by positivity) hz hl hu
  refine hb'.trans_eq (congrArg (fun w : ℝ => w • (1 : CMatrix A)) ?_)
  rw [pow_add]
  field_simp

end StrongAdditivity
