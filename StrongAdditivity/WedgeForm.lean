import StrongAdditivity.ColumnGeometry
import StrongAdditivity.MovingColumns
import StrongAdditivity.KappaPositive

/-! # The wedge equality and operator inequality in quadratic form -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x y : Fin 3 → ℝ} {ε : ℝ} {H Y : RMat}

namespace Axes
variable (e : Axes (gram x y ε))

def price (e : Axes (gram x y ε)) (i : Fin 3) := e.kappa i (i+1)

theorem price_pos (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε) (i : Fin 3) :
    0 < e.price i :=
  e.kappa_pos (gram_pos x y hε) (gram_negative hx hy ε) (by revert i; decide)

def wedgeForm (e : Axes (gram x y ε)) (Y : RMat) :=
  (∑ i, wedgeTerm Y i (x i) (y i) (e.price i)) + ε * pair Y Y

theorem skew_diagonal (hs : Yᵀ = -Y) :
    (∑ i, ∑ j, (-gram x y ε i j / e.kappa i j) * Y i j ^ 2)
      = ∑ i, 2*x i*y i / e.price i * Y i (i+1)^2 := by
  let f (i j : Fin 3) := (-gram x y ε i j / e.kappa i j) * Y i j ^ 2
  have h₀ (i) : f i i = 0 := by simp [f,skew_trace hs]
  have h₁ (i j) : f j i = f i j := by
    have he : gram x y ε j i = gram x y ε i j := congrArg (fun M : RMat => M i j) e.symm
    have hn : Y j i = -Y i j := congrArg (fun M : RMat => M i j) hs
    simp only [f,he,hn,neg_sq,e.kappa_symm i j]
  have h₂ (i) : 2*x i*y i / e.price i * Y i (i+1)^2 = 2*f i (i+1) := by
    unfold f
    rw [price,gram_cross]
    ring
  change (∑ i, ∑ j, f i j) = _
  simp only [h₂,Fin.sum_univ_three,h₀]
  change _ = 2*f 0 1 + 2*f 1 2 + 2*f 2 0
  rw [h₁ 0 1,h₁ 1 2,h₁ 2 0]
  ring

/-- The identity in (wedge), evaluated on any skew matrix, using half the Frobenius norm. -/
theorem wedge_eq (hs : Yᵀ = -Y) :
    e.wedgeForm Y = pair Y (gram x y ε * Y) +
      ∑ i, ∑ j, (-gram x y ε i j / e.kappa i j) * Y i j ^ 2 := by
  rw [e.skew_diagonal hs,gram_pair,wedgeForm]
  simp only [wedgeTerm, Finset.sum_add_distrib]
  ring

theorem wedge (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε) (hs : Yᵀ = -Y) :
    e.wedgeForm Y ≤ pair Y (gram x y ε * Y + Y * gram x y ε + (2:ℝ) • e.omega Y) / 2 := by
  rw [e.wedge_eq hs, pair_add, pair_add, pair_smul,skew_balance _ hs]
  linarith only [e.skew (gram_complex_pos x y hε) (gram_negative hx hy ε) hs]

end Axes

end Six

end StrongAdditivity
