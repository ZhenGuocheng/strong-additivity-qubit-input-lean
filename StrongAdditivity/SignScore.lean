import StrongAdditivity.SignLoss
import StrongAdditivity.FineTails

/-! # Dimension-free comparison with the uncut objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (u : Regulation I) (Y : I → CMatrix A) {p : ℝ}

theorem ordered_sum_loss (m : Matching I) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ (∑ i, value (ordered p (penaltyMap m i)) Y) -
      ∑ i, value (ordered p (signMap (smoothLevel p) m i)) Y ∧
    (∑ i, value (ordered p (penaltyMap m i)) Y) -
      (∑ i, value (ordered p (signMap (smoothLevel p) m i)) Y) ≤
      Fintype.card I * (1088 * tupleMass Y * p^118) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (ordered_loss m i Y hp hp').1,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ordered_loss m i Y hp hp').2)

theorem sign_total (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ value (penaltyAverage u p) Y - value (signAverage u p) Y ∧
    value (penaltyAverage u p) Y - value (signAverage u p) Y ≤
      Fintype.card I * (2176 * tupleMass Y * p^118) := by
  obtain ⟨h₁,h₂⟩ := ordered_sum_loss Y u.row hp hp'
  obtain ⟨h₃,h₄⟩ := ordered_sum_loss (adjBlocks Y) u.col hp hp'
  rw [tupleMass_adj] at h₄
  have he (i : I) : value (ordered p (penaltyAdj u.col i)) Y =
      value (ordered p (penaltyMap u.col i)) (adjBlocks Y) := by
    simp only [value,ordered,integrate,penalty_adj_value]
  have hf (i : I) : value (ordered p (signAdj (smoothLevel p) u.col i)) Y =
      value (ordered p (signMap (smoothLevel p) u.col i)) (adjBlocks Y) := by
    simp only [value,ordered,integrate,signAdj,GainMap.value_adj]
  have hg : value (penaltyAverage u p) Y - value (signAverage u p) Y =
      ((∑ i, value (ordered p (penaltyMap u.row i)) Y) +
        (∑ i, value (ordered p (penaltyAdj u.col i)) Y)) -
      ((∑ i, value (ordered p (signMap (smoothLevel p) u.row i)) Y) +
        (∑ i, value (ordered p (signAdj (smoothLevel p) u.col i)) Y)) := rfl
  simp only [hg,he,hf]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

section
variable {u} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (o : Ordering u) {K : I → Matrix B E ℂ} {C : CMatrix I} {c : ℝ}
    (hk : OrthogonalMap K (fun _ => 1))

theorem smooth_change (hp : 0 < p) (hp' : p ≤ 1) :
    let err := (blockCost (adjustedCost o C c p) Y).re - value (smoothed o hk p) Y -
      (c * tupleMass Y - objective o K C Y)
    0 ≤ err ∧ err ≤ u.ε * Fintype.card I * (68*(64/59)+2176) * tupleMass Y * p^118 := by
  have hd : value (average o hk p) Y - value (smoothed o hk p) Y =
      u.ε * (value (penaltyAverage u p) Y - value (signAverage u p) Y) := by
    simp only [value,average,smoothed]
    ring
  have hs := split (C := C) (c := c) o hk hp Y
  obtain ⟨ht,hn⟩ := penalty_tail_fine Y u hp hp'
  obtain ⟨hh,hb⟩ := sign_total u Y hp hp'
  dsimp only
  constructor
  · linarith only [hs,hd,mul_nonneg u.pos.le ht,mul_nonneg u.pos.le hh]
  linarith only [hs,hd,mul_le_mul_of_nonneg_left hn u.pos.le,mul_le_mul_of_nonneg_left hb u.pos.le]

theorem smooth_dominated (hma : Majorant o K C c) (hp : 0 < p) (hp' : p ≤ 1) :
    Dominated (smoothed o hk p) (adjustedCost o C c p) := by
  intro D _ _ Z
  have he := (smooth_change (C := C) (c := c) Z o hk hp hp').1
  exact sub_nonneg.mp ((sub_nonneg.mpr (hma Z)).trans (sub_nonneg.mp he))

theorem smooth_near (hp : 0 < p) (hp' : p ≤ 1) (hy : tupleMass Y ≤ 2)
    (hg : c * tupleMass Y - objective o K C Y ≤ p^112) :
    (blockCost (adjustedCost o C c p) Y).re - value (smoothed o hk p) Y ≤
      (1 + u.ε * Fintype.card I * (68*(64/59)+2176)*2) * p^112 := by
  have he := (smooth_change (C := C) (c := c) Y o hk hp hp').2
  have ha : tupleMass Y * p^118 ≤ 2*p^112 :=
    mul_le_mul hy (pow_le_pow_of_le_one hp.le hp' (by decide)) (by positivity) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left ha
    (by have := u.pos; positivity : 0 ≤ u.ε * Fintype.card I * (68*(64/59)+2176))
  linarith only [he,hb,hg]

end

end StrongAdditivity.IntegralProbe
