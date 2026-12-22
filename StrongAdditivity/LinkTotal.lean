import StrongAdditivity.PairIntegral
import StrongAdditivity.PenaltyScore
import StrongAdditivity.LinkPhase

/-! # Matching identities and monotonicity for the full penalty -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq I] in
theorem side_link (m : Matching I) (Y : I → CMatrix A) :
    side m Y (Ioc 0 1) = m.sumPairs link (rowG Y) := by
  have h (i) : link (rowG Y i) (rowG Y (m.mate i)) =
      mixInt m i Y (Ioc 0 1) + mixInt m (m.mate i) Y (Ioc 0 1) := by
    rw [mixInt,mixInt,← integral_add (mix_weight m i Y zero_le_one le_rfl).1
      (mix_weight m (m.mate i) Y zero_le_one le_rfl).1]
    simp only [link,gainBoth,mul_add,mixing,m.flip]
  simp only [Matching.sumPairs,Matching.total,side,h,Finset.sum_add_distrib]
  rw [m.sum_mate (fun i => mixInt m i Y (Ioc 0 1))]
  ring

omit [DecidableEq I] in
theorem penalty_link (u : Regulation I) (Y : I → CMatrix A) :
    penalty u Y (Ioc 0 1) = u.row.sumPairs link (rowG Y) + u.col.sumPairs link (colG Y) := by
  rw [penalty,side_link,side_link]
  have he : rowG (adjBlocks Y) = colG Y := by
    funext i; simp only [rowG,colG,adjBlocks,Matrix.conjTranspose_conjTranspose]
  rw [he]

theorem link_mono {X W E : CMatrix A} (hx : 0 ≤ X) (hw : X ≤ W) (he : 0 ≤ E) :
    link X E ≤ link W E := by
  apply setIntegral_mono_on (both_integrable hx he) (both_integrable (hx.trans hw) he)
    measurableSet_Ioc
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (density_pos ht.1).le
  unfold gainBoth
  apply add_le_add (mixGain_mono hx hw (smul_nonneg ht.1.le he))
  rw [mixGain_comm E,mixGain_comm E]
  exact mixGain_mono (smul_nonneg ht.1.le hx) (smul_le_smul_of_nonneg_left hw ht.1.le) he

omit [DecidableEq I] in
theorem link_total_mono (m : Matching I) {X W : I → CMatrix A} (hx : ∀ i, 0 ≤ X i)
    (hw : ∀ i, X i ≤ W i) : m.sumPairs link X ≤ m.sumPairs link W := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply (link_mono (hx i) (hw i) (hx _)).trans
  rw [link_comm,link_comm (W i)]
  exact link_mono (hx _) (hw _) ((hx i).trans (hw i))

omit [DecidableEq I] in
theorem penalty_mono (u : Regulation I) {Y W : I → CMatrix A}
    (h : ∀ i, rowG Y i ≤ rowG W i ∧ colG Y i ≤ colG W i) :
    penalty u Y (Ioc 0 1) ≤ penalty u W (Ioc 0 1) := by
  rw [penalty_link,penalty_link]
  exact add_le_add (link_total_mono _ (rowG_pos Y) (fun i => (h i).1))
    (link_total_mono _ (colG_pos Y) (fun i => (h i).2))

omit [DecidableEq I] in
theorem link_change (u : Regulation I) {Y W : I → CMatrix A} (i : I)
    (h : ∀ j, j ≠ i → W j = Y j) :
    penalty u W (Ioc 0 1) = penalty u Y (Ioc 0 1) +
      (link (rowG W i) (rowG Y (u.row.mate i)) - link (rowG Y i) (rowG Y (u.row.mate i))) +
      (link (colG W i) (colG Y (u.col.mate i)) - link (colG Y i) (colG Y (u.col.mate i))) := by
  rw [penalty_link,penalty_link,
    u.row.sumPairs_change (X := rowG Y) (Y := rowG W) link_comm i
      (fun j hj => by rw [rowG,h j hj,rowG]),
    u.col.sumPairs_change (X := colG Y) (Y := colG W) link_comm i
      (fun j hj => by rw [colG,h j hj,colG])]
  ring

end StrongAdditivity.IntegralProbe
