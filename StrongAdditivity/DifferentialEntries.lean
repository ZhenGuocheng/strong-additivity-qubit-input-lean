import StrongAdditivity.LogDifferential
import StrongAdditivity.Polar

/-! # Testing D log on mixed spectral entries and the radial direction -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

theorem derivative_entry (hx : X.PosDef) (D : CMatrix A)
    (L : CMatrix A →L[ℝ] ℂ) {x y : ℝ} (hp : 0 < x) (hq : 0 < y)
    (he : ∀ t ∈ Icc (0:ℝ) 1, L (logField X D t) = logKernel x y t • L D) :
    L (logDifferential X D) = Complex.ofReal (dslope Real.log x y) * L D := by
  rw [logDifferential,← L.integral_comp_comm (field_int hx D)]
  have ha := integral_logKernel hp hq
  rw [intervalIntegral.integral_of_le zero_le_one] at ha
  rw [setIntegral_congr_fun measurableSet_Ioc
    (show EqOn (fun t => L (logField X D t)) (fun t => logKernel x y t • L D) (Ioc 0 1) from
      fun t h => he t ⟨h.1.le,h.2⟩),integral_smul_const,ha,Complex.real_smul]

def betweenEntry (U V : BasisU A) (i j : A) : CMatrix A →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => between U V M i j
      map_add' := by intros; simp [between,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp [between] }

theorem differential_diagonal (hx : X.PosDef) (D : CMatrix A) {U : BasisU A} {d : A → ℝ}
    (hf : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) (i j : A) :
    inFrame U (logDifferential X D) i j =
      Complex.ofReal (dslope Real.log (d i) (d j)) * inFrame U D i j := by
  apply derivative_entry hx D (betweenEntry U U i j) (hd i) (hd j)
  intro t ht
  have hr := frame_logRes hf hd ht
  change between U U (_ * D * _) i j = _ • between U U D i j
  rw [between_right U hr,between_left U hr,logKernel,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem differential_radial (hx : X.PosDef) : logDifferential X X = 1 := by
  let U := hx.isHermitian.eigenvectorUnitary
  apply inFrame_inj U
  ext i j
  have hf := hermitian_frame hx.isHermitian
  rw [differential_diagonal hx X hf hx.eigenvalues_pos,hf,inFrame_one]
  by_cases hi : i = j
  · subst j
    rw [dslope_same,(Real.hasDerivAt_log (hx.eigenvalues_pos i).ne').deriv]
    simp [realDiag,(hx.eigenvalues_pos i).ne']
  simp [realDiag,hi]

end StrongAdditivity.IntegralProbe
