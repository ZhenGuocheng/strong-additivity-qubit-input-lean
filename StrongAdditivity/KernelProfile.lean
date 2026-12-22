import StrongAdditivity.CoreCompression
import StrongAdditivity.SchurProfile
import StrongAdditivity.PhaseBand

/-! # The scale-dependent diagonal estimate for the positive resolvent kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T : CMatrix A} {U : BasisU A} {d : A → ℝ}
    {p q C l z : ℝ} {s : Finset A}

theorem compress_kernel (hx : 0 ≤ X) (he : inFrame U X = realDiag d)
    (hz : 0 < z) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hs : ∀ i ∈ s, r ≤ d i + z)
    (h : cut U s * core X T z * cut U s ≤ b • (1 : CMatrix A)) :
    cut U s * kernel X T z * cut U s ≤ (b * (r⁻¹)^2) • (1 : CMatrix A) := by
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
  rw [mul_smul]
  refine le_trans ?_ (h₂.trans (smul_le_smul_of_nonneg_left h₃ hb))
  change P * (R * core X T z * R) * P ≤ R * (P * core X T z * P) * R
  apply le_of_eq
  simp only [← Matrix.mul_assoc]
  rw [hc, Matrix.mul_assoc _ P R, hc, ← Matrix.mul_assoc]

theorem above_algebra (hl : 0 < l) (hz : l ≤ z) :
    (z/l) ^ (1-1/64:ℝ) * (16 * C * l) * (z⁻¹)^2 = (16*C) * profile l z ^ 2 := by
  have hz' := hl.trans_le hz
  rw [profile_above hl hz,Real.div_rpow hz'.le hl.le,mul_pow,
    ← Real.rpow_mul_natCast hl.le,← Real.rpow_mul_natCast hz'.le,
    inv_pow,← Real.rpow_two]
  calc
    _ = 16*C * (l ^ (1-(1-1/64):ℝ) * z ^ ((1-1/64)-2:ℝ)) := by
      rw [Real.rpow_sub hl 1 (1-1/64),Real.rpow_one,Real.rpow_sub hz' (1-1/64) 2]
      ring
    _ = _ := by norm_num

theorem kernel_profile (hx : X.PosDef) (he : 0 ≤ E) (hf : inFrame U X = realDiag d)
    (hl : 0 < l) (hs : InBand d (4/5) l s) (hC : 0 ≤ C) (hz : 0 < z)
    (h : BandBound (gradient X E) U d (4/5) C) :
    cut U s * kernel X E z * cut U s ≤ (16*C * profile l z ^ 2) • (1 : CMatrix A) := by
  have hm := core_compressed_le hx he hf hl
    (s := s) (fun i hi => by linarith [(hs i hi).2]) hC (h l hl s hs)
  have hx' := hx.posSemidef.nonneg
  rcases le_total z l with hw | hw
  · have ha := (sandwich_cut_mono U s (core_mono hx' he hz hw)).trans hm
    have hr := compress_kernel hx' hf hz (by positivity) hl
      (fun i hi => (hs i hi).1.trans (le_add_of_nonneg_right hz.le)) ha
    refine hr.trans_eq (congrArg (fun b : ℝ => b • (1 : CMatrix A)) ?_)
    rw [profile_below hl hz hw,← Real.rpow_mul_natCast hl.le,
      show (-1/2:ℝ)*↑(2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
    field_simp
  · have hp := (one_le_div hl).mpr hw
    have hg := core_growth hx' he hl hp
    rw [div_mul_cancel₀ z hl.ne'] at hg
    have h₁ := sandwich_cut_mono U s hg
    rw [Matrix.mul_smul,Matrix.smul_mul] at h₁
    have h₂ := h₁.trans (smul_le_smul_of_nonneg_left hm (Real.rpow_nonneg (div_pos hz hl).le _))
    rw [smul_smul] at h₂
    have hr := compress_kernel hx' hf hz (by positivity) hz
      (fun i hi => le_add_of_nonneg_left (hl.le.trans (hs i hi).1)) h₂
    rwa [above_algebra hl hw] at hr

end StrongAdditivity.IntegralProbe
