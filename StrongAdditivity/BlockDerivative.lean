import StrongAdditivity.LabelCalculus
import StrongAdditivity.KernelConvolution
import StrongAdditivity.TrialHessian

/-! # Mixed spectral entries of the derivative of the two-label logarithm -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}

def blockEntry (b e : Bool) (U V : BasisU A) (i j : A) :
    CMatrix (Bool × A) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => between U V (tile b e M) i j
      map_add' := by intros; simp [between,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp [between] }

theorem entry_formula {f : Bool → CMatrix A} (h : ∀ b, (f b).PosDef)
    (D : CMatrix (Bool × A)) (b e : Bool) {U V : BasisU A} {d g : A → ℝ}
    (hu : inFrame U (f b) = realDiag d) (hv : inFrame V (f e) = realDiag g)
    (hd : ∀ i, 0 < d i) (hg : ∀ i, 0 < g i) (i j : A) :
    between U V (tile b e (logDifferential (labelOp f) D)) i j =
      Complex.ofReal (dslope Real.log (g j) (d i)) * between U V (tile b e D) i j := by
  apply derivative_entry (label_posDef h) D (blockEntry b e U V i j) (hg j) (hd i)
  intro t ht
  change between U V (tile b e (logField _ _ _)) i j = _ • between U V (tile b e D) i j
  rw [logField,label_res h ht,tile_right,tile_left,between_right U (frame_logRes hv hg ht),
    between_left V (frame_logRes hu hd ht),logKernel,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem log_tile {f : Bool → CMatrix A} (h : ∀ b, (f b).PosDef)
    (b e : Bool) (hne : b ≠ e) :
    tile b e (cfc Real.log (labelOp f)) = 0 := by
  rw [label_cfc (fun i => (h i).isHermitian),tile_label,ite_eq_right hne]

theorem entry_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dslope Real.log y x * y = shiftKernel (-(Real.log x - Real.log y)) := by
  rw [neg_sub,← log_slope_kernel hy hx,mul_comm,dslope_log_symm]

theorem entry_psi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dslope Real.log y x * (√x * √y) = Harmonic.psi (Real.log x - Real.log y) := by
  rw [Harmonic.psi,← log_slope_kernel hx hy,neg_sub,sub_div,Real.exp_sub,
    ← Real.log_sqrt hx.le,← Real.log_sqrt hy.le,Real.exp_log (Real.sqrt_pos.mpr hy),
    Real.exp_log (Real.sqrt_pos.mpr hx)]
  have hx' := Real.sqrt_pos.mpr hx
  field_simp
  ring_nf
  rw [Real.sq_sqrt hx.le]

end StrongAdditivity.IntegralProbe
