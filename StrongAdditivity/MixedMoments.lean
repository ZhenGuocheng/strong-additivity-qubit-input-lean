import StrongAdditivity.RootConnector
import StrongAdditivity.RatioMoments
import StrongAdditivity.SpectralIntegral

/-! # The weighted Hilbert–Schmidt estimate from individual spectral cells -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Regulation.Samples
variable {A : Type} [Fintype A] [DecidableEq A] {x y V Z : CMatrix A}
    {f : ℝ → ℝ}

def cellMass (x y V : CMatrix A) (a d : A) :=
  Complex.normSq (between (eigU x) (eigU y) V a d)

theorem cell_left (hx : IsUnit x) (y V : CMatrix A) (a d : A) :
    cellMass x y (leftRoot x * V) a d = eigD x a * cellMass x y V a d := by
  rw [cellMass,between_left _ (eig_root hx),Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,Real.sq_sqrt (eig_pos hx a).le]
  rfl

theorem cell_right (hy : IsUnit y) (x V : CMatrix A) (a d : A) :
    cellMass x y (V * leftRoot y) a d = eigD y d * cellMass x y V a d := by
  rw [cellMass,between_right _ (eig_root hy),Complex.normSq_mul,Complex.normSq_ofReal,
    ← sq,Real.sq_sqrt (eig_pos hy d).le,mul_comm]
  rfl

theorem cell_balance (hx : IsUnit x) (hy : IsUnit y) (V : CMatrix A) (a d : A) :
    eigD x a * cellMass x y (relativeLink x y V) a d =
      eigD y d * cellMass x y V a d := by
  rw [← cell_left hx,relative_link hx,cell_right hy]

theorem cell_total (x y V : CMatrix A) :
    (∑ a, ∑ d, cellMass x y V a d) = HS V ^ 2 := by
  rw [HS_sq,← mixed_sq (eigU x) (eigU y),hsSq_sum]
  rfl

theorem weighted_shift_sq (hx : IsUnit x) (hy : IsUnit y)
    (hf : ∀ s, |f s| ≤ 8 * Real.exp (-|s|/4)) (V : CMatrix A) (c : ℝ) :
    HS (spectralShift x y V f c * leftRoot y)^2 ≤
      (8 * Real.exp (-|c|/4))^2 *
        (HS (leftRoot x * V)^2 + HS (relativeLink x y V * leftRoot y)^2) := by
  simp only [← cell_total x y,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => ?_
  rw [cell_right hy,cell_left hx,cell_right hy]
  have he : cellMass x y (spectralShift x y V f c) a d =
      f (c+logGap x y a d)^2 * cellMass x y V a d := by
    rw [cellMass,spectralShift,mult_entry,Complex.normSq_mul,Complex.normSq_ofReal,← sq]
    rfl
  rw [he,mul_left_comm (eigD y d)]
  exact decay_moment hf c (eig_pos hx a) (eig_pos hy d) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (cell_balance hx hy V a d)

end StrongAdditivity.IntegralProbe
