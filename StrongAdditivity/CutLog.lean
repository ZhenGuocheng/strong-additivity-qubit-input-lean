import StrongAdditivity.LogOnSupport

/-! # Continuous approximants exact on each fixed finite spectrum -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator

def cutLog (n : ℕ) (t : ℝ) := Real.log (max |t| ((n:ℝ)+1)⁻¹) * min 1 (|t| * ((n:ℝ)+1))

theorem continuous_cutLog (n : ℕ) : Continuous (cutLog n) := by
  have hp (t : ℝ) : 0 < max |t| ((n:ℝ)+1)⁻¹ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  exact ((continuous_id.abs.max continuous_const).log (fun t => (hp t).ne')).mul
    (continuous_const.min (continuous_id.abs.mul continuous_const))

theorem cutLog_limit (t : ℝ) : ∀ᶠ n in atTop, cutLog n t = Real.log t := by
  by_cases ht : t = 0
  · exact Eventually.of_forall fun n => by simp [cutLog,ht]
  have hh := abs_pos.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt |t|⁻¹
  filter_upwards [eventually_ge_atTop k] with n hn
  have hl : |t|⁻¹ ≤ (n:ℝ)+1 := hk.le.trans
    ((Nat.cast_le.mpr hn).trans (by linarith))
  have he := (inv_le_iff_one_le_mul₀ hh).mp hl
  rw [mul_comm] at he
  rw [cutLog,min_eq_left he,max_eq_left ((inv_le_iff_one_le_mul₀ (by positivity)).mpr
    he),mul_one,Real.log_abs]

variable {A : Type} [Fintype A] [DecidableEq A]

theorem log_exact (M : CMatrix A) : ∀ᶠ n in atTop, cfc (cutLog n) M = cfc Real.log M := by
  have h : ∀ᶠ n in atTop, ∀ t ∈ spectrum ℝ M, cutLog n t = Real.log t :=
    Matrix.finite_real_spectrum.eventually_all.mpr fun t _ => cutLog_limit t
  exact h.mono fun _ hn => cfc_congr (fun {x} hx => hn x hx)

theorem continuous_cut_cfc {U : Type} [TopologicalSpace U] {M : U → CMatrix A}
    (hm : Continuous M) (hh : ∀ x, (M x).IsHermitian) (n : ℕ) :
    Continuous (fun x => cfc (cutLog n) (M x)) :=
  Continuous.cfc_of_mem_nhdsSet (s := univ) _ univ_mem hm (fun x => (hh x).isSelfAdjoint)
    (continuous_cutLog n).continuousOn

end StrongAdditivity.IntegralProbe
