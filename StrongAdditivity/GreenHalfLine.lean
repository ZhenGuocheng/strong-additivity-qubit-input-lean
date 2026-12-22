import StrongAdditivity.GreenAverage
import StrongAdditivity.PositiveSubstitution
import StrongAdditivity.FiniteBands

/-! # Half-line resolvent representation of a logarithm increment -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}

theorem green_integral (hx : X.PosDef) (ht : 0 ≤ T) (P : CMatrix A) :
    IntegrableOn (fun z => trPair P (greenGap X T z)) (Ioi 0) ∧
    (∫ z in Ioi 0, trPair P (greenGap X T z)) = trPair P (logInc X T) := by
  let f := fun z => trPair P (greenGap X T z)
  let g := fun s => trPair P (resDiff X (X+T) s)
  have h : Averages g (trPair P (logInc X T)) :=
    avg_log_diff (hx.add_posSemidef (nonneg_iff_posSemidef.mp ht)) hx P
  have he : EqOn g (fun s : ℝ => (s^2)⁻¹ • f (s⁻¹-1)) (Ioo 0 1) := by
    intro s hs
    have hz : 0 < s⁻¹-1 := sub_pos.mpr ((one_lt_inv₀ hs.1).mpr hs.2)
    have hs' := hs.1
    dsimp only [g,f]
    rw [resDiff_green hx ht ⟨hs.1.le,hs.2.le⟩ hs' hz (by field_simp),trPair_smul,
      inv_pow,smul_eq_mul]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.integrable
  have heq := h.value
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo he,← integral_Ioc_eq_integral_Ioo,
    reciprocal_integral 1 f,sub_self] at heq
  refine ⟨?_,heq⟩
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have hc := hi.congr_fun he measurableSet_Ioo
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hc
  have hj := (reciprocal_integrable 1 f).mp hc
  rwa [sub_self] at hj

end StrongAdditivity.IntegralProbe
