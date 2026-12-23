import StrongAdditivity.HalfMoment
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Compact truncations of the real frequency axis -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped CompactlySupported
open Set
namespace MomentCut
variable {f : ℝ → ℝ}

def taper (n : ℕ) (z : ℝ) := min 1 (max 0 ((n : ℝ)+1-|z|))

theorem taper_cont (n : ℕ) : Continuous (taper n) :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_id.abs))

theorem taper_range (n : ℕ) (z : ℝ) : taper n z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem core (n : ℕ) (z : ℝ) (hz : |z| ≤ n) : taper n z = 1 :=
  min_eq_left ((show 1 ≤ (n:ℝ)+1-|z| by linarith).trans (le_max_right _ _))

def truncate (hf : Continuous f) (n : ℕ) : C_c(ℝ,ℝ) where
  toFun z := taper n z * f z
  continuous_toFun := (taper_cont n).mul hf
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((n : ℝ)+1)) (b := (n : ℝ)+1))
    intro z hz
    apply abs_le.mp
    by_contra! he
    exact hz (by simp [taper,max_eq_left (by linarith : (n:ℝ)+1-|z| ≤ 0)])

theorem truncate_apply (hf : Continuous f) (n : ℕ) (z : ℝ) :
    truncate hf n z = taper n z * f z := rfl

theorem exact (hf : Continuous f) (z : ℝ) :
    ∀ᶠ n in atTop, truncate hf n z = f z := by
  obtain ⟨n,hn⟩ := exists_nat_gt |z|
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [truncate_apply,core _ _ (hn.le.trans (Nat.cast_le.mpr hk)),one_mul]

theorem bound (hf : Continuous f) (n : ℕ) (z : ℝ) : |truncate hf n z| ≤ |f z| := by
  rw [truncate_apply,abs_mul,abs_of_nonneg (taper_range n z).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (taper_range n z).2

theorem error (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) (n : ℕ) (z : ℝ) :
    |truncate hf n z - f z| ≤ (c * Real.exp (-(n:ℝ)/2)) * Real.exp |z| := by
  by_cases hz : |z| ≤ (n:ℝ)
  · rw [truncate_apply,core _ _ hz,one_mul,sub_self,abs_zero]
    positivity
  have he : |truncate hf n z - f z| ≤ |f z| := by
    obtain ⟨hp,hq⟩ := taper_range n z
    rw [truncate_apply,← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hq)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  apply (he.trans (hb z)).trans
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc

end MomentCut

end StrongAdditivity.IntegralProbe
