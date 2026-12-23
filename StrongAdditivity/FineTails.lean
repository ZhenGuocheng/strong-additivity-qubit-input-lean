import StrongAdditivity.FineMix
import StrongAdditivity.PenaltyScore

/-! # Discarded mass in the ordered link integral -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {p : ℝ} (m : Matching I) (i : I) (Y : I → CMatrix A)

omit [DecidableEq I] in
theorem fine_bound {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    mixing m i Y t ≤ 34*tupleMass Y*fineWeight t := by
  apply (fine_mix (rowG_pos Y i) (rowG_pos Y (m.mate i)) ht.1 ht.2).trans
  change 17 * fineWeight t * (hsSq (Y i) + hsSq (Y (m.mate i))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hsSq_le_mass Y i)
    (hsSq_le_mass Y (m.mate i))) (fine_pos ht.1).le]

omit [DecidableEq I] in
theorem pair_tail_fine (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ∧
    mixInt m i Y (Ioc 0 1) - mixInt m i Y (Ioc (cutoff p) 1) ≤
      34*tupleMass Y*(64/59*p^118) := by
  have hl := (cutoff_pos hp).le
  have he := cutoff_small hp hp'
  have hi := (mix_weight m i Y hl he).1
  have ht := (mix_weight m i Y zero_le_one le_rfl).1.mono_set (Ioc_subset_Ioc_left hl)
  have hs : mixInt m i Y (Ioc 0 1) = mixInt m i Y (Ioc 0 (cutoff p)) +
      mixInt m i Y (Ioc (cutoff p) 1) := by
    unfold mixInt
    have hd : Disjoint (Ioc 0 (cutoff p)) (Ioc (cutoff p) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_gt h₂.1
    rw [← setIntegral_union hd measurableSet_Ioc hi ht,
      Ioc_union_Ioc_eq_Ioc hl he]
  rw [hs,add_sub_cancel_right]
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun _ ht => mul_nonneg (density_pos ht.1).le
    (mix_nonneg m i Y ht.1.le)),?_⟩
  rw [← fine_mass hp,← integral_const_mul]
  apply setIntegral_mono_on hi ((fine_integrable hl).const_mul _) measurableSet_Ioc
  intro t ht
  rw [mul_left_comm (34*tupleMass Y)]
  exact mul_le_mul_of_nonneg_left (fine_bound m i Y ⟨ht.1,ht.2.trans he⟩) (density_pos ht.1).le

variable (u : Regulation I)

omit [DecidableEq I] in
theorem side_tail_fine (m : Matching I) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ∧
    side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (34*tupleMass Y*(64/59*p^118)) := by
  rw [side,side,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (pair_tail_fine m i Y hp hp').1,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (pair_tail_fine m i Y hp hp').2)

omit [DecidableEq I] in
theorem penalty_tail_fine (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ∧
    penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (68*tupleMass Y*(64/59*p^118)) := by
  obtain ⟨h₁,h₂⟩ := side_tail_fine Y u.row hp hp'
  obtain ⟨h₃,h₄⟩ := side_tail_fine (adjBlocks Y) u.col hp hp'
  rw [tupleMass_adj] at h₄
  unfold penalty
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end StrongAdditivity.IntegralProbe
