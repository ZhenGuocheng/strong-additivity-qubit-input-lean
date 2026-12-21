import StrongAdditivity.TrialGram
import StrongAdditivity.CubicTrace

/-! # Uniform third-order error for an upper triangular perturbation -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [Fintype F] {V Z : Matrix D F ℂ} {b h r η : ℝ}

theorem relative_step (hη : 0 < η) (hη' : η ≤ 1) (hg : Zᴴ * Z ≤ η^2 • (Vᴴ * V)) :
    (V+Z)ᴴ * (V+Z) ≤ Vᴴ * V + (3*η) • (Vᴴ * V) ∧
    Vᴴ * V ≤ (V+Z)ᴴ * (V+Z) + (3*η) • (Vᴴ * V) := by
  have hv := (posSemidef_conjTranspose_mul_self V).nonneg
  have he : (η⁻¹ • Zᴴ) * (η⁻¹ • Zᴴ)ᴴ ≤ Vᴴ * V := by
    rw [conjTranspose_smul,star_trivial,conjTranspose_conjTranspose,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← sq, inv_pow]
    exact (smul_le_smul_of_nonneg_left hg (inv_nonneg.mpr (sq_nonneg η))).trans_eq
      (inv_smul_smul₀ (pow_pos hη 2).ne' _)
  obtain ⟨h₁,h₂⟩ := gram_close (X := Vᴴ) (P := Vᴴ * V)
    (by rw [conjTranspose_conjTranspose]) he hη.le hη'
  simp only [smul_inv_smul₀ hη.ne',← Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose] at h₁ h₂
  exact ⟨h₁,h₂.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by linarith) hv))⟩

theorem trial_order (hη : 0 < η) (hη' : η ≤ 1)
    (hg : trialSquare Z h ≤ η^2 • trialBase V b) :
    -((3*η) • trialBase V b) ≤ trialDiff V Z h ∧
    trialDiff V Z h ≤ (3*η) • trialBase V b := by
  have he : (trialStep Z h)ᴴ * trialStep Z h ≤ η^2 • ((twoCopy V Z b 0)ᴴ * twoCopy V Z b 0) := by
    rw [step_gram, trial_gram_zero]; exact hg
  obtain ⟨ha,hb⟩ := relative_step hη hη' he
  rw [← twoCopy_add,trial_gram_zero,trial_gram] at ha hb
  rw [add_assoc] at hb
  have hl := sub_nonneg.mpr hb
  rw [add_sub_cancel_left] at hl
  exact ⟨neg_le_iff_add_nonneg.mpr hl,le_of_add_le_add_left ha⟩

variable [DecidableEq F]

theorem trial_cubic (hp : (trialBase V b).PosDef) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hg : trialSquare Z h ≤ η^2 • trialBase V b) :
    let P := trialBase V b
    let D := trialDiff V Z h
    let Q := trialSquare Z h
    |g (P+D) - g P - gVelocity P D - (logForm P D - logForm P Q)/2| ≤
      28 * η^3 * P.trace.re := by
  have hd : (trialDiff V Z h).IsHermitian := by
    rw [show trialDiff V Z h = (twoCopy V Z b h)ᴴ * twoCopy V Z b h - trialBase V b by
      rw [trial_gram,add_sub_cancel_left]]
    exact (posSemidef_conjTranspose_mul_self _).isHermitian.sub hp.isHermitian
  have hq : 0 ≤ trialSquare Z h := by
    rw [← step_gram]
    exact (posSemidef_conjTranspose_mul_self _).nonneg
  obtain ⟨h₁,h₂⟩ := trial_order hη (by linarith) hg
  have hl := cubic_trace hp hd (by positivity : 0 ≤ 3*η) (by linarith) h₁ h₂
  have hv := logForm_relative hp (nonneg_iff_posSemidef.mp hq).isHermitian
    ((neg_nonpos.mpr (hq.trans hg)).trans hq) hg
  have hb := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hη.le (by linarith) (by decide : 3 ≤ 4)) hp.posSemidef.trace_nonneg.1
  have ha := logForm_nonneg hp (trialSquare Z h)
  dsimp only
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]

end StrongAdditivity
