import StrongAdditivity.MomentIntegral
import StrongAdditivity.LogResidual

/-! # Integrated profile of a two-copy gain -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

open MeasureTheory

def kernelAverage (V Z : Matrix D F ℂ) (t : ℝ) :=
  (Classical.choice (svd_exists V)).moment Z (fun z => shiftKernel (z-t))

theorem kernelAverage_continuous (V Z : Matrix D F ℂ) : Continuous (kernelAverage V Z) :=
  (Classical.choice (svd_exists V)).moment_continuous Z (f := fun z t => shiftKernel (z-t))
    fun _ => continuous_shiftKernel.comp (continuous_const.sub continuous_id)

namespace GainMap
variable (S : GainMap I) (Y Z : I → Matrix D F ℂ)

def kernelGap (t : ℝ) := S.delta (kernelAverage (combine S.K Y) (combine S.K Z) t)
  (fun i => kernelAverage (Y i) (Z i) t)

def profile (t : ℝ) := ip (combine S.K Z) (S.rightLog Y Z) + S.kernelGap Y Z t

theorem kernelGap_continuous : Continuous (S.kernelGap Y Z) :=
  S.delta_continuous (kernelAverage_continuous _ _) (fun _ => kernelAverage_continuous _ _)

theorem profile_continuous : Continuous (S.profile Y Z) :=
  continuous_const.add (S.kernelGap_continuous Y Z)

structure Relative (r : ℝ) : Prop where
  block : ∀ i, RelativeGram (Y i) (Z i) r
  combined : RelativeGram (combine S.K Y) (combine S.K Z) r

variable {S Y Z} {r R : ℝ}

theorem kernelGap_integral (hg : S.Relative Y Z r) (hr : 0 < r) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, S.kernelGap Y Z t) -
      (hsSq (S.residual Y Z) / 2 + ip (combine S.K (omegaBlocks Y Z)) (S.residual Y Z) +
       R * ip (combine S.K Z) (S.residual Y Z))| ≤
      48 * Real.exp (-(R/2)) * r * tupleMass Y := by
  let V := combine S.K Y
  let T := combine S.K Z
  have h := S.delta_bound Y (X := (∫ t in (-R)..R, kernelAverage V T t) -
    (hsSq (logDiff V T)/2 + R * ip T (logDiff V T) + kernelOffset R * hsSq T))
    (x := fun i => (∫ t in (-R)..R, kernelAverage (Y i) (Z i) t) -
      (hsSq (logDiff (Y i) (Z i))/2 + R * ip (Z i) (logDiff (Y i) (Z i)) +
        kernelOffset R * hsSq (Z i)))
    (c := 24 * Real.exp (-(R/2)) * r) (by positivity)
    ((Classical.choice (svd_exists V)).kernel_moment_integral hg.combined hr hR)
    (fun i => (Classical.choice (svd_exists (Y i))).kernel_moment_integral (hg.block i) hr hR)
  dsimp only [V,T] at h
  rw [S.delta_sub,S.delta_add,S.delta_add,S.delta_mul,S.linear_pair,S.delta_mul,S.delta_mass] at h
  simp only [show ∀ x : ℝ, x/2 = (2:ℝ)⁻¹ * x from fun x => by ring] at h
  rw [S.delta_mul,S.quadratic_pair,show (2:ℝ)⁻¹ * R = R/2 by ring] at h
  unfold kernelGap
  rw [S.delta_integral (kernelAverage_continuous _ _) (fun i => kernelAverage_continuous _ _)]
  convert h using 2
  · ring
  · ring

theorem profile_integral (hg : S.Relative Y Z r) (hr : 0 < r) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, S.profile Y Z t) - S.integratedTerm Y Z R| ≤
      48 * Real.exp (-(R/2)) * r * tupleMass Y := by
  unfold profile integratedTerm
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((S.kernelGap_continuous Y Z).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  convert kernelGap_integral hg hr hR using 2
  ring

end GainMap
end StrongAdditivity
