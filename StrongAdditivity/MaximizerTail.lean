import StrongAdditivity.GradientBound
import StrongAdditivity.ExponentialTail
import StrongAdditivity.IntegralSupremum
import StrongAdditivity.PeakRepair

/-! # Uniform exponential bounds on all directed links of each maximizer -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ R : ℝ}

def tailCost (b R : ℝ) :=
  integratingFactor (gradConst b) 2 * Real.exp (-(4/gradConst b)*R^(1/64:ℝ))

theorem tailCost_pos (b R : ℝ) : 0 < tailCost b R :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem Pressure.tail (h : Pressure u Y b) (hb : 0 < b) (hδ : 0 < δ) (hy : GramFloor δ Y)
    (hm : tupleMass Y = 1) (hr : 2 ≤ R) (i : I) :
    excess (colG Y i) (colG Y (u.col.mate i)) R⁻¹ ≤ tailCost b R := by
  have hx : (colG Y i).PosDef := pd_of_lower hδ (hy i).2
  have he := colG_pos Y (u.col.mate i)
  have hg := gradient_bound hx he hb.le (h.phase hδ hy i)
  have ht := exponential_tau hx he (gradConst_pos hb) hg hr
  have hm' : (colG Y (u.col.mate i)).trace.re ≤ 1 := by
    rw [colG,Matrix.trace_mul_comm]
    exact (hsSq_le_mass Y _).trans hm.le
  exact ht.trans (mul_le_of_le_one_right (tailCost_pos b R).le hm')

theorem Attains.tails (h : Attains o K C Y) (hd : CycleData u K C a)
    (hδ : 0 < δ) (hy : GramFloor δ Y) (hb : 0 < b)
    (hB : Budget o K C a (bestScore o K C) b) (hr : 2 ≤ R) :
    (∀ i, excess (rowG Y i) (rowG Y (u.row.mate i)) R⁻¹ ≤ tailCost b R) ∧
    (∀ i, excess (colG Y i) (colG Y (u.col.mate i)) R⁻¹ ≤ tailCost b R) := by
  obtain ⟨h₁,h₂⟩ := h.pressure hd.regular hd.small hd.herm hB
    (best_unit o hd.regular.orthogonal C h.unit)
  refine ⟨?_,h₁.tail hb hδ hy h.unit hr⟩
  intro i
  have hm : tupleMass (adjBlocks Y) = 1 := by rw [tupleMass_adj,h.unit]
  have hh := h₂.tail hb hδ hy.adj hm hr i
  simpa only [colG,adjBlocks,Matrix.conjTranspose_conjTranspose,rowG,Regulation.swap] using hh

end StrongAdditivity.IntegralProbe
