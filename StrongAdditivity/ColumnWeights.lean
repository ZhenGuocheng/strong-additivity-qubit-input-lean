import StrongAdditivity.RealPairing
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Column weights, rotation factor and scalar Cauchy inequalities -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def colWeight (x y : ℝ) := x^2 + y^2
def turn (x y : ℝ) := 2*x*y / colWeight x y
def allowance (x y κ : ℝ) := colWeight x y + 2*x*y / κ

variable {x y κ d : ℝ}

theorem weight_pos (hx : 0 < x) (y : ℝ) : 0 < colWeight x y :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg y)

theorem turn_pos (hx : 0 < x) (hy : 0 < y) : 0 < turn x y := by
  unfold turn
  have := weight_pos hx y
  positivity

theorem allowance_pos (hx : 0 < x) (hy : 0 < y) (hk : 0 < κ) :
    0 < allowance x y κ := by
  unfold allowance
  have := weight_pos hx y
  positivity

theorem allowance_eq (hx : 0 < x) (y : ℝ) (hk : 0 < κ) :
    allowance x y κ = colWeight x y * ((turn x y + κ) / κ) := by
  have hw := weight_pos hx y
  rw [allowance,turn]
  field_simp
  ring

theorem weighted_square (hd : 0 < d) (a b : ℝ) :
    2 * a * b ≤ a^2/d + d*b^2 := by
  apply (mul_le_mul_iff_right₀ hd).mp
  field_simp
  nlinarith only [sq_nonneg (a-d*b)]

theorem cauchy_form {a b z : ℝ} (h : ∀ r : ℝ, 2*r*z ≤ a + r^2*b) : z^2 ≤ a*b := by
  have hh : ∀ r : ℝ, 0 ≤ b*(r*r) + (-2*z)*r + a := by
    intro r
    linarith only [h r]
  have hd := discrim_le_zero hh
  unfold discrim at hd
  linarith only [hd]

theorem cauchy_cancel {a z : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (h : z^2 ≤ a*z) :
    z ≤ a := by
  rcases hz.eq_or_lt with he | he
  · exact he ▸ ha
  · exact (mul_le_mul_iff_left₀ he).mp (by simpa only [sq] using h)

end Six

end StrongAdditivity
