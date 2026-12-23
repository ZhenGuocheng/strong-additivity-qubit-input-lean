import StrongAdditivity.WeightedLog
import StrongAdditivity.LabelCost
import StrongAdditivity.CenterGain

/-! # A uniform relative logarithm bound on the row side -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
variable {m : Matching I}

def logFactor (I : Type) [Fintype I] (d a x : ℝ) :=
  Real.log (Fintype.card I) - Real.log (ratio I a (2/x))⁻¹ +
    (sizeCost (Fintype.card I) d + Real.log (2/x))

omit [DecidableEq I] in
theorem reference_tuple (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (Z : I → CMatrix A) :
    √(tupleMass (act (fun i => cfc Real.log (reference m Y i)) Z -
      act (fun i => logLeft (Y i)) Z)) ≤ Real.log (2/x) * √(tupleMass Z) := by
  have hb := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith) : 1 ≤ 2/x)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (tupleMass_nonneg _),tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,act,act,← Matrix.sub_mul,← mul_pow]
  exact pow_le_pow_left₀ (HS_nonneg _) (reference_log hy hx hx' hc Z i) _

theorem row_log [Nonempty I] (S : GainMap I) (hg : GramControl S.K a)
    (ha : 0 < a) (ha' : a ≤ 1) (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i)
    (hr : RowSupport m S.K) (Z : I → CMatrix A) :
    HS (S.leftLog Y Z) ≤ logFactor I (Fintype.card S.B) a x * √(tupleMass Z) := by
  have ht := weighted_log hg ha ha' hy hx hx' hc hr Z
  have hb := ratio_large (I := I) ha ha' ((le_div_iff₀ hx).mpr (by linarith) : 1 ≤ 2/x)
  have hp : 0 ≤ Real.log (Fintype.card I) - Real.log (ratio I a (2/x))⁻¹ := by
    rw [Real.log_inv]
    exact sub_nonneg.mpr ((neg_nonpos.mpr (Real.log_nonneg hb)).trans
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))
  have hu := ht.trans (mul_le_mul_of_nonneg_left (S.orthogonal.HS_le S.bounded Z) hp)
  have hk (i : I) : hsSq (S.K i) ≤ 1 := (S.orthogonal.weight i).trans_le (S.bounded i)
  have hv := cost_labels hk Z
  have hw := (S.orthogonal.HS_le S.bounded _).trans (reference_tuple hy hx hx' hc Z)
  rw [combine_sub] at hw
  unfold GainMap.leftLog logFactor
  rw [add_mul,add_mul]
  refine (HS_triangle _ _ _).trans (add_le_add hu ?_)
  rw [add_sub_assoc]
  exact (HS_add _ _).trans (add_le_add hv hw)

end StrongAdditivity.RelativeLog
