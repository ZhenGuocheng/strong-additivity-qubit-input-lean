import StrongAdditivity.OrbitShape
import StrongAdditivity.MeanEnergies
import StrongAdditivity.SecondTest

/-! # The Hessian bound on real skew-symmetric matrices from phase variations -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

def kappa (e : Axes A) (i j : Fin 3) := -e.logarithm i j

def slopeCost (e : Axes A) (i j : Fin 3) := e.kappa i j / (-A i j)

theorem kappa_symm (i j) : e.kappa j i = e.kappa i j := by
  rw [kappa,kappa,← Matrix.transpose_apply e.logarithm,e.log_symm]

theorem slopeCost_symm (i j) : e.slopeCost j i = e.slopeCost i j := by
  have hh : A j i = A i j := congrArg (fun M : RMat => M i j) e.symm
  rw [slopeCost,slopeCost,hh,e.kappa_symm]

theorem velocity (H : RMat) :
    gVelocity (toC A) (toC H) = pair e.logarithm H + H.trace := by
  rw [gVelocity,← e.c_log,Matrix.add_mul,Matrix.one_mul,Matrix.trace_add,Complex.add_re,
    ← toC_mul,toC_trace,toC_trace,pair_symmetric e.log_symm]

theorem orbit_curvature (hz : Zᵀ = -Z) :
    gVelocity (toC A) (toC (acceleration A Z)) =
      -(∑ i, ∑ j, e.slopeCost i j * Z i j ^ 2) := by
  rw [e.velocity,acceleration_trace A hz,add_zero,pair_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [acceleration,Matrix.of_apply,slopeCost,kappa,neg_div_neg_eq]
  ring

theorem skew_hessian (h : (toC A).PosDef) (ha : NegativeOff A) (hz : Zᵀ = -Z) :
    pair Z (e.L Z) ≤ ∑ i, ∑ j, e.slopeCost i j * Z i j ^ 2 := by
  have hx := e.symm
  have hs : inFrame (basisC e.U) (orbit A Z 0) = realDiag e.d := by
    rw [orbit_zero,e.spectral]
  have hd := deriv_g_velocity (orbit_deriv A Z 0) (speed_deriv ha hz)
    ((orbit_off hx ha hz 0).positive h) (Eventually.of_forall fun t => orbit_herm hx hz t)
    (by rw [speed_zero ha hz]; exact velocity_herm hz) hs e.pos
  have hm (t : ℝ) : g (orbit A Z t) ≤ g (orbit A Z 0) := by
    rw [orbit_zero]
    exact (orbit_off hx ha hz t).gain h
  have hu := second_nonpos (orbit_entropy h hx ha hz) hd hm
  rw [orbit_zero,speed_zero ha hz,e.hessian_skew,e.orbit_curvature hz] at hu
  exact sub_nonpos.mp hu

end Axes

end Six

end StrongAdditivity
