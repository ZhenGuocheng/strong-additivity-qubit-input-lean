import StrongAdditivity.PlaneBlock
import StrongAdditivity.RootMotion

/-! # Matrix derivatives of a moving two-coordinate block -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator
variable {p q u : ℝ → ℝ} {a b c t : ℝ}

theorem deriv_single (i j : Fin 3) (ha : HasDerivAt p a t) :
    HasDerivAt (fun s => toC (single i j (p s))) (toC (single i j a)) t := by
  apply matrixDeriv_iff.mpr
  intro k l
  simp only [toC_apply,Matrix.single_apply]
  split_ifs
  · exact ha.ofReal_comp
  · simpa using (hasDerivAt_const t (0:ℂ))

theorem deriv_plane (i : Fin 3) (ha : HasDerivAt p a t) (hb : HasDerivAt q b t)
    (hc : HasDerivAt u c t) :
    HasDerivAt (fun s => toC (planeBlock i (p s) (q s) (u s)))
      (toC (planeBlock i a b c)) t := by
  simp only [planeBlock,toC_add]
  exact (((deriv_single i i ha).add (deriv_single (i+1) (i+1) hb)).add
    (deriv_single i (i+1) hc)).add (deriv_single (i+1) i hc)

theorem deriv_atom (i : Fin 3) (ha : HasDerivAt p a t) (hb : HasDerivAt q b t)
    (hp : 0 < p t) (hq : 0 < q t) :
    HasDerivAt (fun s => toC (atom i (√(p s)) (√(q s))))
      (toC (planeBlock i a b (crossV (√(p t)) (√(q t)) a b))) t :=
  deriv_plane i (deriv_square_root ha hp) (deriv_square_root hb hq) (deriv_crossV ha hb hp hq)

theorem deriv_block_speed (i : Fin 3) (ha : HasDerivAt p a t) (hb : HasDerivAt q b t)
    (hp : 0 < p t) (hq : 0 < q t) :
    HasDerivAt (fun s => toC (planeBlock i a b (crossV (√(p s)) (√(q s)) a b)))
      (toC (planeBlock i 0 0 (crossE (√(p t)) (√(q t)) a b))) t :=
  deriv_plane i (hasDerivAt_const _ _) (hasDerivAt_const _ _) (deriv_crossE ha hb hp hq)

end Six

end StrongAdditivity
