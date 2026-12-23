import StrongAdditivity.ParametricTest
import StrongAdditivity.SignMaps
import StrongAdditivity.JointMaps

/-! # Borel tests on the signed and two-label families -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I U : Type} [DecidableEq I] [TopologicalSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]

structure CoefficientFamily (S : U → GainMap I) : Prop where
  eval : ∀ {P}, (∀ x, P (S x)) → Parameters P S
  dual : ∀ {P}, (∀ x, P (S x).adj) → Parameters P (fun x => (S x).adj)

theorem coefficients_family {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (K : U → I → Matrix B E ℂ) (q : U → I → ℝ)
    (ho : ∀ x, OrthogonalMap (K x) (q x)) (hb : ∀ x i, q x i ≤ 1)
    (hk : Continuous K) (hq : Continuous q) :
    CoefficientFamily (fun x => ⟨B,E,K x,q x,ho x,hb x⟩) := by
  constructor
  · intro P hp
    exact parameter_coefficients K q ho hb hk hq hp
  intro P hp
  exact parameter_coefficients (fun x => adjBlocks (K x)) q (fun x => (ho x).adj) hb
    (continuous_pi fun i => ((continuous_apply i).comp hk).matrix_conjTranspose) hq hp

theorem parameter_sign (l : Segment) (m : Matching I) (i : I) : CoefficientFamily (signMap l m i) := by
  apply coefficients_family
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


variable {i k : I}

theorem parameter_row (h : i ≠ k) : CoefficientFamily (rowMap h) := by
  exact coefficients_family (fun z => slots i k (row z false) (row z true))
    (fun z => charges i k (rowWeight z false) (rowWeight z true))
    (fun z => (rowMap h z).orthogonal) (fun z => (rowMap h z).bounded)
    (continuous_slots _ _ (continuous_row _) (continuous_row _))
    (continuous_charges _ _ (continuous_rowWeight _) (continuous_rowWeight _))

theorem parameter_col (h : i ≠ k) : CoefficientFamily (colMap h) := by
  exact coefficients_family (fun z => slots i k (column z false) (column z true))
    (fun z => charges i k (colWeight z false) (colWeight z true))
    (fun z => (colMap h z).orthogonal) (fun z => (colMap h z).bounded)
    (continuous_slots _ _ (continuous_column _) (continuous_column _))
    (continuous_charges _ _ (continuous_colWeight _) (continuous_colWeight _))

end StrongAdditivity.IntegralProbe
