import StrongAdditivity.GramMotion
import StrongAdditivity.RadialCurve

/-! # First derivative of the gain along an interior line -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator

def movingMatrix (ε : ℝ) (p : Slot → ℝ) := toC (gram (xRoot p) (yRoot p) ε)

def movingSpeed (ε : ℝ) (p r : Slot → ℝ) :=
  gVelocity (movingMatrix ε p) (toC (first p r)) - classicalSpeed p r

theorem gain_real (p : Slot → ℝ) (ε : ℝ) :
    gainAt ε p = g (movingMatrix ε p) - ∑ i, phi (p i) := by
  rw [gainAt, regG, gram_signed, movingMatrix]

variable {f : ℝ → Slot → ℝ} {r : Slot → ℝ} {t ε : ℝ}

theorem Moving.face (h : Moving f r t) : FaceMotion f r t := fun i => Or.inl (h i)

theorem moving_pos (p : Slot → ℝ) (hε : 0 < ε) : (movingMatrix ε p).PosDef :=
  gram_complex_pos _ _ hε

theorem Moving.gain (h : Moving f r t) (hε : 0 < ε) :
    HasDerivAt (fun s => gainAt ε (f s)) (movingSpeed ε (f t) r) t := by
  simp only [gain_real]
  exact (deriv_g (M := fun s => movingMatrix ε (f s)) (h.gram_first ε) (moving_pos _ hε)
    (Eventually.of_forall fun _ => (moving_pos _ hε).isHermitian)).sub h.face.classical

end Six

end StrongAdditivity
