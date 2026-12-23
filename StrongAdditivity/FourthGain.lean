import StrongAdditivity.FourthExpansion
import StrongAdditivity.TrialFlux

/-! # Fourth-order trial expansion and cancellation of the mass terms -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

namespace GainMap

variable {S : GainMap I} {Y Z : I → Matrix D F ℂ} {c r b h t : ℝ}

structure RightBound (S : GainMap I) (Y Z : I → Matrix D F ℂ) (r : ℝ) : Prop where
  block : ∀ i, (Z i)ᴴ * Z i ≤ r • ((Y i)ᴴ * Y i)
  combined : (combine S.K Z)ᴴ * combine S.K Z ≤ r • ((combine S.K Y)ᴴ * combine S.K Y)

theorem expansion_fourth (hg : S.Relative Y Z c) (hr : S.RightBound Y Z r) (hb : 0 < b)
    (h : ℝ) :
    |S.value (trialTuple Y Z b h) - (1+b^2) * S.value Y - h^2 * S.profile Y Z (Real.log (b^2))| ≤
      (h^4*r^2/b^2) * tupleMass Y := by
  rw [← S.value_trial_zero Y Z b,S.value_trial,S.value_trial,← S.shear_delta,
    ← S.delta_sub,← S.delta_mul,← S.delta_sub]
  have ha {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      {V T : Matrix D F ℂ} (hv : RelativeGram V T c) (hw : Tᴴ*T ≤ r • (Vᴴ*V)) :
      |G (twoCopy V T b h) - G (twoCopy V T b 0) - h^2 * shearTerm V T b| ≤
        (h^4/2*r^2/b^2) * hsSq V :=
    (Classical.choice (svd_exists V)).fourth_right hv hw hb h
  exact (S.delta_bound Y (by positivity) (ha hg.combined hr.combined)
    (fun i => ha (hg.block i) (hr.block i))).trans_eq (by ring)

theorem flux_fourth (hg : S.Relative Y Z c) (hr : S.RightBound Y Z r)
    (hh : 0 < h) (t : ℝ) :
    |S.flux Y Z h t - S.profile Y Z t| ≤ h^2 * r^2 * Real.exp (-t) * tupleMass Y := by
  have ha := expansion_fourth hg hr (copyScale_pos t) h
  rw [copyScale_sq,Real.log_exp] at ha
  rw [flux,div_sub' (pow_pos hh 2).ne',abs_div,abs_of_pos (pow_pos hh _)]
  refine (div_le_div_of_nonneg_right ha (sq_nonneg _)).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

end GainMap

end StrongAdditivity
