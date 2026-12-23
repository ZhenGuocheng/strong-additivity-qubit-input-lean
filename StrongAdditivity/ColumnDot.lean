import StrongAdditivity.ColumnGeometry
import StrongAdditivity.ColumnMotion

/-! # Testing the Gram velocity against a symmetric matrix -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def columnDot (H : RMat) (i : Fin 3) (x y a b : ℝ) :=
  relWeight x y a b * along H i x y + eta x y a b * across H i x y

variable {x y κ : ℝ} {H : RMat}

theorem column_dot (hh : Hᵀ = H) (i : Fin 3) (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    pair H (planeBlock i a b (crossV x y a b)) = columnDot H i x y a b := by
  have hs : H (i+1) i = H i (i+1) := congrArg (fun M : RMat => M i (i+1)) hh
  obtain ⟨ha,hb,hc⟩ := column_components hx hy a b
  rw [pair_block,columnDot]
  simp only [along,across,rowMix,hs]
  linear_combination H i i * ha + H (i+1) (i+1) * hb + 2 * H i (i+1) * hc

theorem kept_split (H : RMat) (i : Fin 3) (hx : 0 < x) (hy : 0 < y)
    (hk : 0 < κ) :
    kept H i x y κ = along H i x y ^ 2 / colWeight x y +
      across H i x y ^ 2 / (colWeight x y * (1 + κ / turn x y)) := by
  have hw := weight_pos hx y
  have hu := turn_pos hx hy
  rw [kept]
  field_simp

theorem column_square (H : RMat) (i : Fin 3) (hx : 0 < x) (hy : 0 < y)
    (hk : 0 < κ) (a b r : ℝ) :
    2*r*columnDot H i x y a b ≤ columnCost x y a b κ + r^2*kept H i x y κ := by
  have hw := weight_pos hx y
  have hu := turn_pos hx hy
  have hd : 0 < colWeight x y * (1 + κ / turn x y) := by positivity
  have h₁ := weighted_square hw (r*along H i x y) (relWeight x y a b)
  have h₂ := weighted_square hd (r*across H i x y) (eta x y a b)
  rw [columnDot,columnCost,kept_split H i hx hy hk]
  simp only [div_eq_mul_inv,mul_pow] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Six

end StrongAdditivity
