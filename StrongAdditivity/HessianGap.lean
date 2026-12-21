import StrongAdditivity.ResolventGap
import StrongAdditivity.HessianOrder

/-! # Controlling the loss in curvature of a positive mixture -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem sandwich_gap {D R S T P : CMatrix A} {t : ℝ} (hd : D.IsHermitian)
    (he : R - S = t • T) (hp : 0 ≤ T) (hr : t • R ≤ P) (hs : t • S ≤ P) :
    sandwich D R R - sandwich D S S ≤ 2 * trPair (D * P * D) T := by
  have hb (X : CMatrix A) (hx : t • X ≤ P) :
      trPair (D * X * D) (R - S) ≤ trPair (D * P * D) T := by
    rw [he, trPair_comm, trPair_comm (D * P * D)]
    have hm := conj_mono hx D
    rw [hd.eq, Matrix.mul_smul, Matrix.smul_mul] at hm
    have hh := trPair_mono hp hm
    rw [trPair_smul, trPair_comm T (D * X * D), ← trPair_smul, trPair_comm] at hh
    exact hh
  have h₁ : sandwich D R R - sandwich D R S ≤ trPair (D * P * D) T := by
    rw [sandwich_left, sandwich_left, hd.eq, ← trPair_sub]
    exact hb _ hr
  have h₂ : sandwich D R S - sandwich D S S ≤ trPair (D * P * D) T := by
    rw [sandwich_right, sandwich_right, hd.eq, ← trPair_sub]
    exact hb _ hs
  linarith

theorem logForm_gap {X Y D : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef)
    (h : X ≤ Y) (hd : D.IsHermitian) :
    logForm X D - logForm Y D ≤ 2 * trPair (D * X⁻¹ * D) (cfc Real.log Y - cfc Real.log X) := by
  apply ((avg_sandwich hx D).sub (avg_sandwich hy D)).mono
    ((avg_log_diff hy hx (D * X⁻¹ * D)).const_mul 2)
  intro t ht
  exact sandwich_gap hd (logRes_gap hx hy ht) (resDiff_nonneg hx hy h ht)
    (logRes_bound hx ht) ((logRes_bound hy ht).trans (pd_inv_antitone hx hy h))

end StrongAdditivity
