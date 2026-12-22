import StrongAdditivity.ProbeMeasure
import StrongAdditivity.JointMaps

/-! # The original weights and the exact change of scale in the pair gains -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {i k : I} (S : GainMap I) (Y : I → CMatrix A)

/-- Undo the factor one half in the normalized label matrices. -/
def unscaled :=
  G ((2:ℝ) • combine S.K Y) - ∑ l, (4 * S.q l) * G (Y l)

theorem unscaled_eq :
    unscaled S Y = 4 * S.value Y + phi 4 * ∑ l, S.q l * hsSq (Y l) := by
  have ht := sub_eq_zero.mp (S.delta_mass Y)
  rw [unscaled,G_real_scale,ht,show (2:ℝ)^2 = 4 by norm_num]
  simp only [GainMap.value,blockGain,mul_assoc,← Finset.mul_sum]
  ring

omit [Fintype I] in
theorem row_weights (h : i ≠ k) (z : Parameter) (l : I) :
    4 * (rowMap h z).q l =
      charges i k (first z ^ 2) ((1 + mix z ^ 2) * second z ^ 2) l := by
  simp only [rowMap,charges,rowWeight,amp,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> ring

omit [Fintype I] in
theorem col_weights (h : i ≠ k) (z : Parameter) (l : I) :
    4 * (colMap h z).q l = charges i k (first z ^ 2) (second z ^ 2) l := by
  simp only [colMap,charges,colWeight,amp,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> ring

omit [Fintype I] in
theorem row_charges (h : i ≠ k) : Continuous fun z => (rowMap h z).q :=
  continuous_charges _ _ (continuous_rowWeight _) (continuous_rowWeight _)

omit [Fintype I] in
theorem col_charges (h : i ≠ k) : Continuous fun z => (colMap h z).q :=
  continuous_charges _ _ (continuous_colWeight _) (continuous_colWeight _)

theorem sum_charges (i k : I) (x y : ℝ) (f : I → ℝ) :
    ∑ l, charges i k x y l * f l = x * f i + y * f k := by
  simp [charges,add_mul,ite_mul,Finset.sum_add_distrib]

end StrongAdditivity.IntegralProbe
