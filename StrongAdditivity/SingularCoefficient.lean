import StrongAdditivity.TrialExpansion
import StrongAdditivity.TrialWeights

/-! # Identification of the trial coefficient in compact singular coordinates -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r b h : ℝ}

namespace SVDBasis
variable (s : SVDBasis V)

theorem schur_coefficient (hg : RelativeGram V Z r) (hb : 0 < b) :
    hsSq (s.coord Z) + Shear.coefficient s.d (s.coord Z) b = s.curvature Z b := by
  have he : Shear.coefficient s.d (s.coord Z) b =
      Real.log (b^2) * hsSq Z + ip Z (Z * logRight V) + dividedGain s.d (s.coord Z) b := by
    rw [Shear.coefficient,← s.moment_const hg,s.ip_logRight hg,dividedGain,moment,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := sq_pos_of_pos (s.pos i)
    have hk := sq_pos_of_pos (s.pos j)
    have hc := mul_pos (sq_pos_of_pos hb) hk
    rw [← Shear.entry_coefficient ha hc,(Shear.integrate_entry ha hc).2,
      Real.log_mul (sq_pos_of_pos hb).ne' hk.ne',vals]
    ring
  rw [s.coord_mass hg,he,curvature,s.dividedGain_moment hb]
  ring

end SVDBasis

end StrongAdditivity
