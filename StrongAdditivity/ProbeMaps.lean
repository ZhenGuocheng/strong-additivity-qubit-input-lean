import StrongAdditivity.ProbeFactors
import StrongAdditivity.ProbeGram

/-! # The two maps in the variational probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I : Type} [DecidableEq I] {i k : I} {X Z : CMatrix Bool} {x y : ℝ}

def rowMap (h : i ≠ k) (z : Parameter) : GainMap I :=
  ⟨Bool,Bool,slots i k (row z false) (row z true),
    charges i k (rowWeight z false) (rowWeight z true),
    slots_inner h (row_inner z false) (row_inner z true) (row_cross z),
    charges_le h (row_bound z false) (row_bound z true)⟩

def colMap (h : i ≠ k) (z : Parameter) : GainMap I :=
  ⟨Bool,Bool,slots i k (column z false) (column z true),
    charges i k (colWeight z false) (colWeight z true),
    slots_inner h (column_inner z false) (column_inner z true) (column_cross z),
    charges_le h ((col_bound z false).trans (by norm_num)) ((col_bound z true).trans (by norm_num))⟩

variable {B E : Type} [Fintype B] [Fintype E] [Fintype I] {a : ℝ}

theorem row_ok (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    (ha : 0 < a) (ha' : a ≤ 1/2) (z : Parameter) :
    Admissible u B E a (rowMap (u.row.ne i).symm z) true := by
  let h := (u.row.ne i).symm
  refine ⟨support _ _ _ _,?_,?_,?_,?_,?_⟩
  · simp only [rowMap,adj_slots]
    exact single_support _ h (row_off z false) (row_off z true)
  · change GramControl (slots i (u.row.mate i) (row z false) (row z true)) a
    refine Lower.control ?_ ha
    intro D F _ _ Y l
    apply le_trans _ (separate_lower h (row_zero z) Y l)
    exact tensor_mono_left (posSemidef_self_mul_conjTranspose _).nonneg
      (smul_le_smul_of_nonneg_right (by linarith) (posSemidef_self_mul_conjTranspose _).nonneg)
  · change holderFactor I Bool ≤ _
    exact le_add_of_nonneg_left (add_nonneg (holderFactor_nonneg _ _) (holderFactor_nonneg _ _))
  · change 2 ≤ _
    omega
  · change 2 ≤ _
    omega

theorem col_ok (u : Regulation I) (B E : Type) [Fintype B] [Fintype E] (i : I)
    (ha : 0 < a) (ha' : a ≤ 1/2) (z : Parameter) :
    Admissible u B E a (colMap (u.col.ne i).symm z) true := by
  let h := (u.col.ne i).symm
  refine ⟨single_support _ h (column_off z false) (column_off z true),?_,?_,?_,?_,?_⟩
  · simp only [colMap,adj_slots]
    exact support _ _ _ _
  · change GramControl (slots i (u.col.mate i) (column z false) (column z true)) a
    refine Lower.control ?_ ha
    exact right_lower (R := root z) h (spot_zero _ _) ha.le (by rw [root_gram]; exact correlation_lower z ha')
      (column_gram z false) (column_gram z true)
  · change holderFactor I Bool ≤ _
    exact le_add_of_nonneg_left (add_nonneg (holderFactor_nonneg _ _) (holderFactor_nonneg _ _))
  · change 2 ≤ _
    omega
  · change 2 ≤ _
    omega

end StrongAdditivity.IntegralProbe
