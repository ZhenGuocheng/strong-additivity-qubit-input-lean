import StrongAdditivity.HalfMoment
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Positive integral rules for spectral measures with exponential moments -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped CompactlySupported
open Set

/-- Continuous functions dominated by a multiple of exp |z|. -/
structure ExpTest (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |f z| ≤ c * Real.exp |z|

theorem half_le_exp (z : ℝ) : SVDBasis.halfWeight z ≤ Real.exp |z| :=
  Real.exp_le_exp.mpr (half_le_self (abs_nonneg _))

theorem one_le_half (z : ℝ) : 1 ≤ SVDBasis.halfWeight z :=
  Real.one_le_exp (by positivity)

theorem half_cont : Continuous SVDBasis.halfWeight :=
  (continuous_id.abs.div_const _).rexp

namespace ExpTest

theorem of_half {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) : ExpTest f :=
  ⟨hf,c,hc,fun z => (hb z).trans (mul_le_mul_of_nonneg_left (half_le_exp _) hc)⟩

theorem of_compact (f : C_c(ℝ,ℝ)) : ExpTest f := by
  obtain ⟨c,hc⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hb (z : ℝ) : |f z| ≤ c := by simpa only [Real.norm_eq_abs] using hc z
  have h₀ := (abs_nonneg _).trans (hb 0)
  exact of_half f.continuous h₀ fun z => (hb z).trans (le_mul_of_one_le_right h₀ (one_le_half z))

theorem exp : ExpTest (fun z => Real.exp |z|) :=
  ⟨continuous_id.abs.rexp,1,zero_le_one,fun z => by simp [abs_of_pos (Real.exp_pos _)]⟩

theorem half : ExpTest SVDBasis.halfWeight :=
  of_half half_cont zero_le_one fun z => by rw [one_mul,abs_of_pos (by
    rw [SVDBasis.halfWeight]; positivity)]

end ExpTest

/-- A positive integral on the class of continuous functions of controlled growth. -/
structure MomentRule (L : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ {f g}, ExpTest f → ExpTest g → L (fun z => f z + g z) = L f + L g
  smul : ∀ {f}, ExpTest f → ∀ a : ℝ, L (fun z => a * f z) = a * L f
  mono : ∀ {f g}, ExpTest f → ExpTest g → (∀ z, f z ≤ g z) → L f ≤ L g

namespace MomentRule
variable {L : (ℝ → ℝ) → ℝ}

def positive (h : MomentRule L) : C_c(ℝ,ℝ) →ₚ[ℝ] ℝ where
  toFun := fun f => L f
  map_add' := fun f g => h.add (.of_compact f) (.of_compact g)
  map_smul' := fun a f => h.smul (.of_compact f) a
  monotone' := fun f g hfg => h.mono (.of_compact f) (.of_compact g) hfg

def measure (h : MomentRule L) := RealRMK.rieszMeasure h.positive

theorem compact_integral (h : MomentRule L) (f : C_c(ℝ,ℝ)) :
    ∫ z, f z ∂h.measure = L f :=
  RealRMK.integral_rieszMeasure h.positive f

end MomentRule

end StrongAdditivity.IntegralProbe
