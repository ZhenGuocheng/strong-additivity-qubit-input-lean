import StrongAdditivity.WeightedResidual
import StrongAdditivity.KernelError
import StrongAdditivity.DerivativeTable

/-! # One estimate for the two directions on the averaging rectangle -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind} {D δ p : ℝ}

def localCost (T S y : CMatrix A) (L : ℝ) :=
  (‖T‖+‖S‖)*HS y*(40*(2*L)^2)*4

theorem mix_error {T S y H Z : CMatrix A} {e : ℝ} (hr : r ∈ Ioc δ (2*δ)) (hδ : 0 < δ) (he : ‖H-r • Z‖ ≤ 40*(2*L)^2*r^2)
    (hb : HS (linkBracket T S y H) ≤ e) :
    δ * linkError T S y Z ≤ localCost T S y L * δ^2 + e := by
  rw [error_eq]
  have h₀ : 0 ≤ r := hδ.le.trans hr.1.le
  apply (mul_le_mul_of_nonneg_right hr.1.le (HS_nonneg _)).trans
  apply (bracket_control h₀ he T S y).trans
  rw [add_comm (localCost _ _ _ _ * _)]
  apply add_le_add hb
  have hh := pow_le_pow_left₀ h₀ hr.2 2
  have hs := HS_nonneg y
  unfold localCost
  convert mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (‖T‖+‖S‖)*HS y*(40*(2*L)^2) by positivity) using 1 <;> ring

theorem averaged_point (h : ∀ i, IsUnit (Y i)) (hn : m = .row → N k = N i)
    (hp : 0 < p) (hp' : p ≤ 1) (hrow : m = .row → p • rowG Y k ≤ rowG Y i)
    (hδ : 0 < δ) (hδ' : 2*δ ≤ 1/2) (hs : 16*(Real.exp D*p⁻¹)*δ ≤ 1)
    (hc : |c| ≤ D) (hr : r ∈ Ioc δ (2*δ)) (b : Bool) :
    let v := atLabel i k b
    let w := atLabel i k (!b)
    δ * derivativeError m (Y v) (Y w) (N v) (N w) (signedShift b c) ≤
      localCost (N v) (N w) (Y w) (Real.exp D*p⁻¹) * δ^2 +
      4 * (Real.exp D)^2 * √(densitySquare (rawSquare m Y N i k) (c,r)) := by
  have hh := window_control hp hp' hc hrow
  have hr' : r ∈ Icc (0:ℝ) (1/2) := ⟨hδ.le.trans hr.1.le,hr.2.trans hδ'⟩
  have hs' : 8*(Real.exp D*p⁻¹)*r ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ Real.exp D*p⁻¹ by positivity)]
  exact mix_error hr hδ (derivative_error h hh hr' hs' b) (weighted_tile hn Y hc hr' b)

end StrongAdditivity.IntegralProbe
