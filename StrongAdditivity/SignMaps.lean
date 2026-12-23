import StrongAdditivity.SignFactor

/-! # Regularized row and column maps on the clipped interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I : Type} [DecidableEq I] [Fintype I] {l : ℝ}

theorem sign_first (l : Segment) :
    hsInner (signSlot l 2 false) (signSlot l 2 false) = ((1:ℝ) : ℂ) := by
  rw [sign_inner l.property]
  norm_num

theorem sign_second (l t : Segment) :
    hsInner (signSlot l (2*√t.val) true) (signSlot l (2*√t.val) true) = (t.val : ℂ) := by
  rw [sign_inner l.property,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sq_sqrt t.property.1]

def signMap (l : Segment) (m : Matching I) (i : I) (t : Segment) : GainMap I :=
  ⟨Bool,Bool,slots i (m.mate i) (signSlot l 2 false) (signSlot l (2*√t.val) true),
    charges i (m.mate i) 1 t,slots_inner (m.ne i).symm (sign_first l) (sign_second l t)
      (sign_cross l _ _),charges_le (m.ne i).symm le_rfl t.property.2⟩

def signAdj (l : Segment) (m : Matching I) (i : I) (t : Segment) : GainMap I :=
  (signMap l m i t).adj

theorem joint_sign (l : Segment) (m : Matching I) (i : I) : Joint (signMap l m i) := by
  apply joint_coefficients
    (fun t : Segment => slots i (m.mate i) (signSlot l 2 false) (signSlot l (2*√t.val) true))
    (fun t : Segment => charges i (m.mate i) 1 t)
    (fun t => slots_inner (m.ne i).symm (sign_first l) (sign_second l t) (sign_cross l _ _))
    (fun t => charges_le (m.ne i).symm le_rfl t.property.2)
  · have hc : Continuous fun t : Segment => spot true (2*√t.val) := by
      refine continuous_matrix fun b e => ?_
      cases b <;> cases e <;> simp [spot] <;> fun_prop
    refine continuous_pi fun k => ?_
    by_cases h : k = m.mate i
    · simp only [slots,h,ite_true,signSlot]
      exact continuous_const.add (continuous_const.mul hc)
    · simp only [slots,h,ite_false,add_zero]
      exact continuous_const
  · refine continuous_pi fun k => ?_
    by_cases h : k = m.mate i <;> simp [charges,h] <;> fun_prop

theorem joint_sign_adj (l : Segment) (m : Matching I) (i : I) : Joint (signAdj l m i) :=
  Joint.adj (joint_sign l m i)

theorem sign_control (l : Segment) (m : Matching I) (i : I) (t : Segment)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : GramControl (signMap l m i t).K a := by
  refine Lower.control ?_ ha
  intro D F _ _ Y k
  apply le_trans _ (separate_lower (m.ne i).symm (sign_zero l 2 (2*√t.val)) Y k)
  exact tensor_mono_left (posSemidef_self_mul_conjTranspose _).nonneg
    (smul_le_smul_of_nonneg_right ha' (posSemidef_self_mul_conjTranspose _).nonneg)

theorem sign_adj_control (l : Segment) (m : Matching I) (i : I) (t : Segment)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2*l.val) (hl : l.val ≤ 1/2) :
    GramControl (signAdj l m i t).K a := by
  simp only [signAdj,GainMap.adj,signMap,adj_slots,signSlot,conjTranspose_mul,spot_herm]
  refine Lower.control ?_ ha
  refine right_lower (R := (signFactor l)ᴴ) (m.ne i).symm (spot_zero _ _) ha.le ?_
    (sign_slot_gram l.property _ _) (sign_slot_gram l.property _ _)
  rw [conjTranspose_conjTranspose,sign_factor l.property]
  exact le_trans (smul_le_smul_of_nonneg_right ha' zero_le_one) (sign_gram_bounds hl).1

theorem sign_ok (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (l t : Segment) :
    Admissible u B E a (signMap l u.row i t) true ∧
    Admissible u B E a (signAdj l u.col i t) false := by
  have hk (m : Matching I) :=
    single_support m (u.col.ne i).symm (sign_off l 2 false) (sign_off l (2*√t.val) true)
  have hb : holderFactor I Bool ≤ Regulation.variationFactor I B :=
    le_add_of_nonneg_left (add_nonneg (holderFactor_nonneg _ _) (holderFactor_nonneg _ _))
  constructor
  · refine ⟨support _ _ _ _,?_,sign_control _ _ _ _ ha ha',hb,?_,?_⟩
    · simp only [signMap,adj_slots]
      exact single_support _ (u.row.ne i).symm (sign_off l 2 false) (sign_off l (2*√t.val) true)
    · change 2 ≤ _
      omega
    · change 2 ≤ _
      omega
  · refine ⟨?_,?_,?_,hb,?_,?_⟩
    · simp only [signAdj,GainMap.adj,signMap,adj_slots]
      exact hk _
    · change RowSupport u.col (adjBlocks (adjBlocks (signMap l u.col i t).K))
      rw [adjBlocks_adj]
      exact support _ _ _ _
    · change GramControl (adjBlocks (adjBlocks (signMap l u.col i t).K)) a
      rw [adjBlocks_adj]
      exact sign_control _ _ _ _ ha ha'
    · change 2 ≤ _
      omega
    · change 2 ≤ _
      omega

end StrongAdditivity.IntegralProbe
