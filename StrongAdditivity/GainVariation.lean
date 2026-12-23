import StrongAdditivity.GainMotion
import StrongAdditivity.ColumnPenalty

/-! # The second derivative formula and its sign -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator
variable {f : ℝ → Slot → ℝ} {r : Slot → ℝ} {t ε : ℝ}

/-- Equation (curv), with the exact second derivative on the open orthant. -/
theorem Moving.curv (h : Moving f r t) (hε : 0 < ε)
    (e : Axes (gram (xRoot (f t)) (yRoot (f t)) ε)) :
    HasDerivAt (fun s => movingSpeed ε (f s) r)
      (pair (first (f t) r) (e.L (first (f t) r)) -
        e.motionEnergy (r ∘ low) (r ∘ high)) t := by
  have hd := deriv_g_velocity (M := fun s => movingMatrix ε (f s))
    (D := fun s => toC (first (f s) r)) (h.gram_first ε) h.gram_second
    (moving_pos _ hε) (Eventually.of_forall fun _ => (moving_pos _ hε).isHermitian)
    (toC_herm (first_symm _ _)) e.spectral e.pos
  rw [e.hessian] at hd
  have hp : fisher (f t) r - gVelocity (movingMatrix ε (f t)) (toC (second (f t) r)) =
      e.motionEnergy (r ∘ low) (r ∘ high) := e.penalty h.pos r
  convert! hd.sub h.face.classical_second using 1
  linarith only [hp]

theorem Moving.curvature (h : Moving f r t) (hε : 0 < ε) :
    ∃ c : ℝ, HasDerivAt (fun s => movingSpeed ε (f s) r) c t ∧ c ≤ 0 := by
  obtain ⟨e⟩ := axes_exist (gram_pos (xRoot (f t)) (yRoot (f t)) hε)
  exact ⟨_,h.curv hε e,e.curvature_nonpos h.pos hε r⟩

end Six

end StrongAdditivity
