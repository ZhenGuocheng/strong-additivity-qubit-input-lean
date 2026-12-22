import StrongAdditivity.PenaltyFamily

/-! # The relative scale and mixing parameter in the two-label probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

abbrev Half := Icc (0 : ℝ) (1/2)
abbrev Parameter := Segment × Half

def fraction (c : ℝ) : Segment := ⟨Real.exp c / (1 + Real.exp c),by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith⟩

def halfClip (r : ℝ) : Half :=
  ⟨max 0 (min (1/2) r),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def coordinates (x : ℝ × ℝ) : Parameter := (fraction x.1,halfClip x.2)

def first (z : Parameter) := √z.1.val
def second (z : Parameter) := √(1 - z.1.val)
def mix (z : Parameter) := z.2.val

@[fun_prop] theorem continuous_coordinates : Continuous coordinates := by
  have he : Continuous fraction := (Real.continuous_exp.div
    ((continuous_const (y := (1 : ℝ))).add Real.continuous_exp)
    (fun c => ne_of_gt (show 0 < 1 + Real.exp c by positivity))).subtype_mk _
  have hh : Continuous halfClip :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  exact (he.comp continuous_fst).prodMk (hh.comp continuous_snd)

@[fun_prop] theorem continuous_first : Continuous first := by unfold first; fun_prop
@[fun_prop] theorem continuous_second : Continuous second := by unfold second; fun_prop
@[fun_prop] theorem continuous_mix : Continuous mix := by unfold mix; fun_prop

theorem first_sq (z : Parameter) : first z ^ 2 = z.1.val :=
  Real.sq_sqrt z.1.property.1

theorem second_sq (z : Parameter) : second z ^ 2 = 1 - z.1.val :=
  Real.sq_sqrt (sub_nonneg.mpr z.1.property.2)

theorem unit_weights (z : Parameter) : first z ^ 2 + second z ^ 2 = 1 := by
  rw [first_sq,second_sq]; ring

theorem mix_range (z : Parameter) : 0 ≤ mix z ∧ mix z ≤ 1/2 := z.2.property

theorem mix_coordinates (c : ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1/2)) :
    mix (coordinates (c,r)) = r := by
  change max 0 (min (1/2) r) = r
  rw [min_eq_right hr.2,max_eq_right hr.1]

theorem scales (c r : ℝ) :
    0 < first (coordinates (c,r)) ∧ 0 < second (coordinates (c,r)) ∧
    first (coordinates (c,r)) / second (coordinates (c,r)) = Real.exp (c/2) := by
  have hl : 0 < (fraction c).val := by dsimp [fraction]; positivity
  have he : 1 - (fraction c).val = 1 / (1 + Real.exp c) := by
    dsimp [fraction]
    field_simp
    ring
  have hh : 0 < 1 - (fraction c).val := he.symm ▸ (by positivity : 0 < 1 / (1 + Real.exp c))
  refine ⟨Real.sqrt_pos.mpr hl,Real.sqrt_pos.mpr hh,?_⟩
  apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.exp_pos (c/2)).le).mp
  change (first (coordinates (c,r)) / second (coordinates (c,r)))^2 = copyScale c ^ 2
  rw [div_pow,first_sq,second_sq,copyScale_sq]
  change (fraction c).val / (1 - (fraction c).val) = _
  rw [he]
  dsimp [fraction]
  field_simp

end StrongAdditivity.IntegralProbe
