import StrongAdditivity.PenaltyPairs

/-! # The penalty as a truncated positive average and a scalar correction -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def side (m : Matching I) (Y : I → CMatrix A) (s : Set ℝ) := ∑ i, mixInt m i Y s

def penalty (u : Regulation I) (Y : I → CMatrix A) (s : Set ℝ) :=
  side u.row Y s + side u.col (adjBlocks Y) s

def penaltyAverage (u : Regulation I) (p : ℝ) : Average I := fun f =>
  (∑ i, ordered p (penaltyMap u.row i) f) + (∑ i, ordered p (penaltyAdj u.col i) f)

variable {p : ℝ} (u : Regulation I) (Y : I → CMatrix A)

theorem penalty_exact (hp : 0 < p) (hp' : p ≤ 1) : Exact (penaltyAverage u p) := by
  unfold penaltyAverage
  apply Exact.add
  · exact Exact.sum Finset.univ (fun i => ordered p (penaltyMap u.row i))
      (fun i => exact_integrate (joint_penalty u.row i) (density_integrable hp hp') continuous_clip)
  · exact Exact.sum Finset.univ (fun i => ordered p (penaltyAdj u.col i))
      (fun i => exact_integrate (joint_adj u.col i) (density_integrable hp hp') continuous_clip)

theorem penalty_mass (hp : 0 < p) (hp' : p ≤ 1) :
    mass (penaltyAverage u p) = 2 * Fintype.card I * (64 * ((p^2)⁻¹ - 1)) := by
  simp only [mass,penaltyAverage,ordered,integrate,mul_one,density_mass hp hp',
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem sum_side (m : Matching I) (hp : 0 < p) :
    ∑ i, value (ordered p (penaltyMap m i)) Y =
      side m Y (Ioc (cutoff p) 1) + correction p * tupleMass Y := by
  simp only [ordered_value m _ Y hp,Finset.sum_add_distrib,← Finset.mul_sum,side]
  rw [m.sum_mate (fun i => hsSq (Y i)),tupleMass_eq]
  simp only [HS_sq]

theorem sum_penalty (hp : 0 < p) :
    value (penaltyAverage u p) Y =
      penalty u Y (Ioc (cutoff p) 1) + 2*correction p * tupleMass Y := by
  have he (i : I) : value (ordered p (penaltyAdj u.col i)) Y =
      value (ordered p (penaltyMap u.col i)) (adjBlocks Y) := by
    simp only [value,ordered,integrate,penalty_adj_value]
  change (∑ i, value (ordered p (penaltyMap u.row i)) Y) +
    (∑ i, value (ordered p (penaltyAdj u.col i)) Y) = _
  simp only [he,sum_side _ _ hp,tupleMass_adj,penalty]
  ring

omit [DecidableEq I] in
theorem side_tail (m : Matching I) (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ∧
    side m Y (Ioc 0 1) - side m Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (4*tupleMass Y*(64/31*p^62)) := by
  rw [side,side,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (pair_tail m i Y hp hp').1,?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (pair_tail m i Y hp hp').2)

omit [DecidableEq I] in
theorem penalty_tail (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ∧
    penalty u Y (Ioc 0 1) - penalty u Y (Ioc (cutoff p) 1) ≤
      Fintype.card I * (8*tupleMass Y*(64/31*p^62)) := by
  obtain ⟨h₁,h₂⟩ := side_tail Y u.row hp hp'
  obtain ⟨h₃,h₄⟩ := side_tail (adjBlocks Y) u.col hp hp'
  rw [tupleMass_adj] at h₄
  unfold penalty
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end StrongAdditivity.IntegralProbe
