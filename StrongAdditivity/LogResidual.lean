import StrongAdditivity.LogFrequency
import StrongAdditivity.GainDelta

/-! # Linear and quadratic spectral moments of a gain -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

def omegaBlocks (Y Z : I → Matrix D F ℂ) (i : I) := logDiff (Y i) (Z i)

namespace GainMap
variable (S : GainMap I) (Y Z : I → Matrix D F ℂ)

def leftLog := logLeft (combine S.K Y) * combine S.K Z -
  combine S.K (fun i => logLeft (Y i) * Z i)

def rightLog := combine S.K Z * logRight (combine S.K Y) -
  combine S.K (fun i => Z i * logRight (Y i))

def residual := logDiff (combine S.K Y) (combine S.K Z) - combine S.K (omegaBlocks Y Z)

theorem residual_eq : S.residual Y Z = S.leftLog Y Z - S.rightLog Y Z := by
  have he : omegaBlocks Y Z = (fun i => logLeft (Y i) * Z i) -
      (fun i => Z i * logRight (Y i)) := rfl
  rw [residual,he,combine_sub,logDiff,leftLog,rightLog]
  abel

omit [DecidableEq D] in
theorem right_pair : S.delta (ip (combine S.K Z)
      (combine S.K Z * logRight (combine S.K Y))) (fun i => ip (Z i) (Z i * logRight (Y i))) =
    ip (combine S.K Z) (S.rightLog Y Z) := S.delta_ip Z _ _

theorem linear_pair : S.delta (ip (combine S.K Z)
      (logDiff (combine S.K Y) (combine S.K Z))) (fun i => ip (Z i) (logDiff (Y i) (Z i))) =
    ip (combine S.K Z) (S.residual Y Z) := S.delta_ip Z (omegaBlocks Y Z) _

theorem quadratic_pair : S.delta (hsSq (logDiff (combine S.K Y) (combine S.K Z)))
      (fun i => hsSq (logDiff (Y i) (Z i))) =
    hsSq (S.residual Y Z) + 2 * ip (combine S.K (omegaBlocks Y Z)) (S.residual Y Z) := by
  have hm := sub_eq_zero.mp (S.delta_mass (omegaBlocks Y Z))
  let X := logDiff (combine S.K Y) (combine S.K Z)
  let W := combine S.K (omegaBlocks Y Z)
  change hsSq X - ∑ i, S.q i * hsSq (omegaBlocks Y Z i) =
    hsSq (X-W) + 2 * ip W (X-W)
  rw [← hm]
  change hsSq X - hsSq W = _
  simp only [← HS_sq,← ip_self]
  rw [ip_sub,ip_sub W X W,ip_comm (X-W) X,ip_comm (X-W) W,ip_sub,ip_sub,ip_comm W X]
  ring

def integratedTerm (R : ℝ) :=
  hsSq (S.residual Y Z)/2 + ip (combine S.K (omegaBlocks Y Z)) (S.residual Y Z) +
  R * ip (combine S.K Z) (S.residual Y Z) + 2*R * ip (combine S.K Z) (S.rightLog Y Z)

end GainMap
end StrongAdditivity
