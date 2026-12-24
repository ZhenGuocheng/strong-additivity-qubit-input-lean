import StrongAdditivity.SmoothModulus
import StrongAdditivity.AveragedDerivative

/-! # The first derivative of the signed functional at any tuple -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} (o : Ordering u)
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a p : ℝ} (h : CycleData u K C a)
    {A : Type} [Fintype A] [DecidableEq A]
    {Y W : I → CMatrix A}

omit [DecidableEq I] [DecidableEq A] in
theorem cost_derivative (hc : C.IsHermitian) (Y Z : I → CMatrix A) :
    HasDerivAt (fun t => (blockCost C (stepBlocks Y Z t)).re) (2 * costPair C Y Z) 0 := by
  have h₁ := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (costPair C Y Z)).const_add
    (blockCost C Y).re
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (blockCost C Z).re
  simp only [stepBlocks,blockCost_step hc]
  simpa using h₁.fun_add h₂

theorem smooth_derivative [Nonempty I] [Nonempty A] (ha : a ≤ 1/2) (c : ℝ) (hp : 0 < p)
    (hp' : p ≤ 1) (hl : cutoff p ≤ 1/2) (Y Z : I → CMatrix A) :
    HasDerivAt (fun t => smoothObjective o h c p (stepBlocks Y Z t))
      (firstForm (smoothed o h.regular.orthogonal p) (adjustedCost o C c p) Y Z) 0 :=
  (average_derivative (smoothed_functional o h ha hp hp' hl) Y Z).sub
    (cost_derivative (adjusted_hermitian o c h.herm p) Y Z)

end StrongAdditivity.IntegralProbe
