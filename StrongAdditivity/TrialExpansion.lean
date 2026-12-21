import StrongAdditivity.TrialCubic
import StrongAdditivity.TrialHessian
import StrongAdditivity.LogFrequency
import StrongAdditivity.ShiftKernel

/-! # The two-copy expansion, including singular and rectangular matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r b h η : ℝ}

namespace SVDBasis
variable (s : SVDBasis V)

theorem dividedGain_moment (hb : 0 < b) (Z : Matrix D F ℂ) :
    dividedGain s.d (s.coord Z) b =
      s.moment Z (fun z => shiftKernel (z - Real.log (b^2))) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hx : 0 < s.d i ^ 2 := s.vals_pos i
  have hy : 0 < s.d j ^ 2 := s.vals_pos j
  rw [log_slope_kernel hx (mul_pos (pow_pos hb _) hy),Real.log_mul (pow_pos hb 2).ne' hy.ne',
    add_comm (Real.log (b^2)),← sub_sub]
  rfl

theorem trial_linear (hg : RelativeGram V Z r) (hb : 0 < b) (h : ℝ) :
    gVelocity (trialBase (realDiag s.d) b) (trialDiff (realDiag s.d) (s.coord Z) h) =
      h^2 * ((1+Real.log (b^2)) * hsSq Z + ip Z (Z * logRight V)) := by
  rw [trial_velocity,← s.moment_const hg, s.ip_logRight hg, moment,← Finset.sum_add_distrib]
  apply congrArg (h^2 * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_mul (pow_pos hb _).ne' (pow_pos (s.pos j) _).ne',← add_assoc, add_mul]
  rfl

def curvature (Z : Matrix D F ℂ) (b : ℝ) :=
  (1+Real.log (b^2)) * hsSq Z + ip Z (Z * logRight V) +
    s.moment Z (fun z => shiftKernel (z - Real.log (b^2)))

theorem expansion (hg : RelativeGram V Z r) (hb : 0 < b) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hs : h^2 * r ≤ η^2 * b^2) :
    |G (twoCopy V Z b h) - G (twoCopy V Z b 0) - h^2 * s.curvature Z b| ≤
      28 * η^3 * ((1+b^2) * hsSq V) := by
  have h₁ := s.right_compress hg
  have he : (realDiag s.d)ᴴ * realDiag s.d = realDiag s.vals := by
    rw [realDiag_adjoint,realDiag_mul]
    exact congrArg realDiag (funext fun i => (sq _).symm)
  rw [← he] at h₁
  have h₂ := trial_cubic (trial_pd s.pos hb) hη hη' (trial_square_le h₁ hs)
  dsimp only at h₂
  rw [s.trial_linear hg hb,trial_hessian s.pos hb,s.dividedGain_moment hb,trial_trace] at h₂
  rw [s.compress_trial hg, s.compress_trial hg,← G_adj,← G_adj (twoCopy _ _ _ 0),
    G,G,conjTranspose_conjTranspose,conjTranspose_conjTranspose,trial_gram_zero,trial_gram,
    s.trace_vals,curvature]
  convert h₂ using 2
  · ring
  · rfl

end SVDBasis
end StrongAdditivity
