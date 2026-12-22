import StrongAdditivity.ContinuousProbes
import StrongAdditivity.AdmissibleProbe

/-! # The continuous one-parameter maps for ordered penalty terms -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

abbrev Segment := Icc (0 : ℝ) 1

def clip (t : ℝ) : Segment :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clip t).val = t := by
  simp [clip,min_eq_right ht.2,max_eq_right ht.1]

theorem continuous_clip : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def penaltyMap (m : Matching I) (i : I) (t : Segment) : GainMap I :=
  GainMap.pair (m.ne i).symm t.property.1 t.property.2

theorem joint_penalty (m : Matching I) (i : I) : Joint (penaltyMap m i) := by
  apply joint_coefficients (fun t : Segment => rowLink i (m.mate i) t)
    (fun t : Segment => linkWeights i (m.mate i) t)
    (fun t => rowLink_orthogonal _ _ t.property.1)
    (fun t => linkWeights_le (m.ne i).symm t.property.2)
  · refine continuous_pi fun k => continuous_matrix fun _ b => ?_
    cases b <;> by_cases h : k = m.mate i <;> simp [rowLink,h]
    all_goals fun_prop
  · refine continuous_pi fun k => ?_
    by_cases h : k = m.mate i <;> simp [linkWeights,h]
    all_goals fun_prop

def penaltyAdj (m : Matching I) (i : I) (t : Segment) := (penaltyMap m i t).adj

theorem joint_adj (m : Matching I) (i : I) : Joint (penaltyAdj m i) :=
  Joint.adj (joint_penalty m i)

variable (m : Matching I) (i : I) (Y : I → CMatrix A)

theorem penalty_value {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (penaltyMap m i (clip t)).value Y =
      mixGain (rowG Y i) (t • rowG Y (m.mate i)) + phi t * hsSq (Y (m.mate i)) := by
  change blockGain (rowLink i (m.mate i) (clip t)) (linkWeights i (m.mate i) (clip t)) Y = _
  rw [clip_val ht,rowG,rowG,rowLink_gain _ _ ht.1,sub_add_cancel]

theorem penalty_adj_value (t : ℝ) :
    (penaltyAdj m i (clip t)).value Y = (penaltyMap m i (clip t)).value (adjBlocks Y) :=
  GainMap.value_adj _ _

end StrongAdditivity.IntegralProbe
