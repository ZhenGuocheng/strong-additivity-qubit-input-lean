import StrongAdditivity.ProbeTrial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Exact mass and tail of the density in the comparison penalty -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Interval
variable {p t : ℝ}

def density (t : ℝ) := t ^ (-1 - 1/64 : ℝ)
def cutoff (p : ℝ) := p ^ 128

theorem cutoff_pos (hp : 0 < p) : 0 < cutoff p := pow_pos hp 128

theorem cutoff_small (hp : 0 < p) (hp' : p ≤ 1) : cutoff p ≤ 1 :=
  pow_le_one₀ hp.le hp'

theorem density_pos (ht : 0 < t) : 0 < density t := Real.rpow_pos_of_pos ht _

theorem density_one (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ density t :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num)

theorem cutoff_away (hp : 0 < p) (hp' : p ≤ 1) : (0 : ℝ) ∉ [[cutoff p,1]] := by
  rw [uIcc_of_le (cutoff_small hp hp')]
  exact fun h => (cutoff_pos hp).not_ge h.1

theorem density_integrable (hp : 0 < p) (hp' : p ≤ 1) :
    IntegrableOn density (Ioc (cutoff p) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (cutoff_small hp hp')]
  exact intervalIntegral.intervalIntegrable_rpow (Or.inr (cutoff_away hp hp'))

theorem density_mass (hp : 0 < p) (hp' : p ≤ 1) :
    (∫ t in Ioc (cutoff p) 1, density t) = 64 * ((p^2)⁻¹ - 1) := by
  rw [← intervalIntegral.integral_of_le (cutoff_small hp hp')]
  unfold density
  rw [integral_rpow (Or.inr ⟨by norm_num,cutoff_away hp hp'⟩),Real.one_rpow,cutoff,
    ← Real.rpow_natCast_mul hp.le,show (128:ℕ) * ((-1-1/64 : ℝ)+1) = -((2:ℕ):ℝ) by norm_num,
    Real.rpow_neg hp.le, Real.rpow_natCast]
  ring

theorem density_root (ht : 0 < t) :
    density t * √t = t ^ (-33/64 : ℝ) := by
  rw [density,Real.sqrt_eq_rpow,← Real.rpow_add ht]
  norm_num

theorem root_integrable {l : ℝ} (hl : 0 ≤ l) :
    IntegrableOn (fun t => density t * √t) (Ioc 0 l) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-33/64 : ℝ)) (Ioc 0 l) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hi.congr_fun (fun _ ht => (density_root ht.1).symm) measurableSet_Ioc

theorem root_mass (hp : 0 < p) :
    (∫ t in Ioc 0 (cutoff p), density t * √t) = 64/31 * p^62 := by
  have hl := (cutoff_pos hp).le
  rw [setIntegral_congr_fun measurableSet_Ioc
    (show EqOn (fun t => density t * √t) (fun t : ℝ => t ^ (-33/64 : ℝ)) (Ioc 0 (cutoff p))
      from fun _ ht => density_root ht.1),← intervalIntegral.integral_of_le hl,
    integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),cutoff,
    ← Real.rpow_natCast_mul hp.le,show (128:ℕ) * ((-33/64 : ℝ)+1) = ((62:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  ring

end StrongAdditivity.IntegralProbe
