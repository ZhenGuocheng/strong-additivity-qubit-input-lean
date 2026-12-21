import StrongAdditivity.TrialCombine
import StrongAdditivity.GainProfile

/-! # Second variation for an orthogonal family of coefficients -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

def shearTerm (V Z : Matrix D F ℂ) (b : ℝ) :=
  (Classical.choice (svd_exists V)).curvature Z b

namespace GainMap
variable (S : GainMap I) (Y Z : I → Matrix D F ℂ) (b h : ℝ)

theorem value_trial : S.value (trialTuple Y Z b h) =
    S.delta (G (twoCopy (combine S.K Y) (combine S.K Z) b h))
      (fun i => G (twoCopy (Y i) (Z i) b h)) := by
  rw [value,blockGain,G_combine_trial]
  rfl

theorem value_trial_zero : S.value (trialTuple Y Z b 0) = (1+b^2) * S.value Y := by
  rw [S.value_trial]
  simp only [twoCopy_zero]
  rw [S.delta_add,S.delta_mul,S.delta_mul,S.delta_mass,mul_zero,add_zero]
  rfl

theorem shear_delta : S.delta (shearTerm (combine S.K Y) (combine S.K Z) b)
    (fun i => shearTerm (Y i) (Z i) b) = S.profile Y Z (Real.log (b^2)) := by
  unfold shearTerm SVDBasis.curvature
  rw [S.delta_add,S.delta_add,S.delta_mul,S.delta_mass,mul_zero,zero_add,S.right_pair]
  rfl

variable {S Y Z b h} {r η : ℝ}

theorem expansion (hg : S.Relative Y Z r) (hb : 0 < b) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hs : h^2 * r ≤ η^2 * b^2) :
    |S.value (trialTuple Y Z b h) - (1+b^2) * S.value Y -
      h^2 * S.profile Y Z (Real.log (b^2))| ≤
      56 * η^3 * (1+b^2) * tupleMass Y := by
  rw [← S.value_trial_zero Y Z b,S.value_trial,S.value_trial,← S.shear_delta,
    ← S.delta_sub,← S.delta_mul,← S.delta_sub]
  have ha {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      {V T : Matrix D F ℂ} (hv : RelativeGram V T r) :
      |G (twoCopy V T b h) - G (twoCopy V T b 0) - h^2 * shearTerm V T b| ≤
        28 * η^3 * (1+b^2) * hsSq V := by
    rw [mul_assoc (28 * η^3)]
    exact (Classical.choice (svd_exists V)).expansion hv hb hη hη' hs
  exact (S.delta_bound Y (by positivity) (ha hg.combined)
    (fun i => ha (hg.block i))).trans_eq (by ring)

end GainMap
end StrongAdditivity
