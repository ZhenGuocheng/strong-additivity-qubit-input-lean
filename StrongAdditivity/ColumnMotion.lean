import StrongAdditivity.ColumnWeights
import StrongAdditivity.Amplitude

/-! # The weight and angular speeds along a line of masses -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def relWeight (x y a b : ℝ) := (a+b) / colWeight x y
def eta (x y a b : ℝ) := (y*a/x - x*b/y) / colWeight x y
def crossV (x y a b : ℝ) := -(a/(2*x)*y + x*(b/(2*y)))
def crossE (x y a b : ℝ) := colWeight x y * eta x y a b ^ 2 / (2 * turn x y)
def columnCost (x y a b κ : ℝ) :=
  colWeight x y * (relWeight x y a b ^ 2 + (1 + κ / turn x y) * eta x y a b ^ 2)

variable {x y κ : ℝ}

theorem fisher_split (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    a^2/x^2 + b^2/y^2 =
      colWeight x y * (relWeight x y a b ^ 2 + eta x y a b ^ 2) := by
  have hw := weight_pos hx y
  rw [relWeight,eta]
  field_simp
  unfold colWeight
  ring

theorem crossE_eq (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    crossE x y a b = x*y/4 * (a/x^2 - b/y^2)^2 := by
  have hw := weight_pos hx y
  rw [crossE,turn,eta]
  field_simp
  ring

theorem cost_eq (hx : 0 < x) (hy : 0 < y) (a b κ : ℝ) :
    columnCost x y a b κ = (a^2/x^2 + b^2/y^2) + 2 * κ * crossE x y a b := by
  rw [fisher_split hx hy,columnCost,crossE]
  have ht := turn_pos hx hy
  field_simp
  ring

theorem cost_nonneg (hx : 0 < x) (hy : 0 < y) (a b : ℝ) (hk : 0 < κ) :
    0 ≤ columnCost x y a b κ := by
  rw [cost_eq hx hy,crossE_eq hx hy]
  positivity

theorem column_components (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    a = relWeight x y a b * x^2 + eta x y a b * x*y ∧
    b = relWeight x y a b * y^2 - eta x y a b * x*y ∧
    crossV x y a b = -relWeight x y a b * x*y + eta x y a b * (x^2-y^2)/2 := by
  have hw := weight_pos hx y
  unfold relWeight eta crossV
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold colWeight <;> ring

end Six

end StrongAdditivity
