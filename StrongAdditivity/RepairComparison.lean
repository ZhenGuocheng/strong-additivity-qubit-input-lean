import StrongAdditivity.IntegralChange
import StrongAdditivity.IntegralMaximizers

/-! # An arbitrary rapid displacement of a continuous near-maximizer -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] [Nonempty I] {Y : w.Tuples}
    (h : CycleData u K C a) (ha : a ≤ 1/2)

def distance (w : u.Samples K C) (Y : w.Tuples) (j : ℕ) :=
  √(tupleMass ((w j).Y - Y j))

/-- Only the norm, near-optimality and distance estimates before and after repair
are needed. In particular no optimality assumption is imposed on the repaired tuple. -/
structure Repair (w : u.Samples K C) (o : Ordering u) (c : ℝ) (Y : w.Tuples) : Prop where
  bound : Majorant o K C c
  unit : ∀ j, tupleMass (Y j) = 1
  gap : w.scale.Fast (fun j => c - objective o K C (Y j))
  close : w.scale.Fast (distance w Y)
  initial : ∀ j, c - objective o K C (Y j) < Real.exp (-√((w.scale.x j)⁻¹))
  tolerance : w.scale.Fast (fun j => Real.exp (-√((w.scale.x j)⁻¹)))

variable (hr : Repair w o c Y)

include hr in
omit [DecidableEq I] [DecidableEq E] [Nonempty I] in
theorem Repair.adaptive :
    ∃ d : w.Cut, (∀ᶠ j in atTop, c * tupleMass (Y j) - objective o K C (Y j) ≤ d.rate j ^ 62) ∧
      w.scale.Fast (fun j => distance w Y j / d.rate j ^ 2) := by
  obtain ⟨d,hd⟩ := w.adaptive_power (hr.close.abs.add hr.gap.abs) 7
  have he : ∀ᶠ j in atTop, |distance w Y j| + |c - objective o K C (Y j)| ≤ d.rate j ^ 128 :=
    hd.mono fun _ hj => (le_abs_self _).trans hj
  refine ⟨d,?_,?_⟩
  · filter_upwards [he] with j hj
    rw [hr.unit,mul_one]
    exact ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hj)).trans
      (pow_le_pow_of_le_one (d.pos j).le (d.small j) (by decide))
  apply (d.fast_rate.pow (by decide : 0 < 126)).of_bound
  filter_upwards [he] with j hj
  rw [abs_div,abs_of_pos (pow_pos (d.pos j) 2),div_le_iff₀ (pow_pos (d.pos j) 2),← pow_add]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hj

include hr in
omit [DecidableEq I] [DecidableEq E] [Nonempty I] in
theorem Repair.small : ∀ᶠ j in atTop, tupleMass ((w j).Y - Y j) ≤ 1 := by
  filter_upwards [hr.close 0] with j hj
  rw [pow_zero] at hj
  have he := (Real.sqrt_le_iff.mp ((le_abs_self _).trans hj)).2
  simpa only [one_pow] using he

include hr h ha in
theorem Repair.value_change (d : w.Cut)
    (hd : w.scale.Fast (fun j => distance w Y j / d.rate j ^ 2)) :
    w.scale.Fast fun j =>
      value (average o h.regular.orthogonal (d.rate j)) (w j).Y -
      value (average o h.regular.orthogonal (d.rate j)) (Y j) := by
  have hb := DecayScale.Moderate.const w.scale (8 * variationFactor I B)
  apply ((scaled_mass o d h.regular.orthogonal).mul_fast (hb.mul_fast hd)).of_bound
  filter_upwards [hr.small] with j hj
  have he := average_change o h ha (d.pos j) (d.small j)
    (Y := Y j) (by rw [hr.unit]; norm_num) (by rw [hr.unit]; norm_num) hj
  apply le_trans he
  unfold distance
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_mul_inv]
  apply le_of_eq
  field_simp [(d.pos j).ne']

end StrongAdditivity.IntegralProbe
