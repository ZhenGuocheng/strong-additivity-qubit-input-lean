import StrongAdditivity.DifferentialEntries
import StrongAdditivity.ResolventExpansion

/-! # Sharp dimension-independent linear and quadratic relative log estimates -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

theorem differential_norm (hx : X.PosDef) (h : RelativeOrder X D c) :
    ‖logDifferential X D‖ ≤ c := by
  have hl := differential_mono hx h.lower
  have hu := differential_mono hx h.upper
  rw [differential_smul,differential_radial hx] at hl hu
  exact (show RelativeOrder (1 : CMatrix A) (logDifferential X D) c from
    ⟨h.pos,hl,hu⟩).norm

theorem log_remainder (hx : X.PosDef) (hy : Y.PosDef)
    (h : RelativeOrder X (Y-X) c) (hc : c ≤ 1/2) :
    ‖cfc Real.log Y - cfc Real.log X - logDifferential X (Y-X)‖ ≤ 2*c^2 := by
  have hi := field_int hx (Y-X)
  have hj := diff_int hx hy
  set F := fun t => logField X (Y-X) t - resDiff X Y t
  have hk : IntegrableOn F (Ioc 0 1) := hi.sub hj
  have ht (t : ℝ) (ht : t ∈ Ioc 0 1) :
      0 ≤ F t ∧ F t ≤ (2*c^2) • logField X X t := by
    have hh : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    dsimp only [F]
    rw [resolvent_expansion hx hy hh]
    obtain ⟨hl,hu⟩ := h.second hx hy hc hh
    have hr := (logRes_pd hx hh).isHermitian.eq
    constructor
    · simpa only [hr,logField] using
        ((nonneg_iff_posSemidef.mp hl).conjTranspose_mul_mul_same (logRes X t)).nonneg
    · simpa only [hr,logField,Matrix.mul_smul,Matrix.smul_mul] using conj_mono hu (logRes X t)
  have hp : 0 ≤ ∫ t in Ioc 0 1, F t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact (ht t ht').1
  have hu := setIntegral_mono_on hk (Integrable.smul (2*c^2) (field_int hx X))
    measurableSet_Ioc (fun t ht' => (ht t ht').2)
  simp only [Pi.smul_apply] at hu
  rw [integral_smul,← logDifferential,differential_radial hx] at hu
  rw [norm_sub_rev,← log_difference hx hy,logDifferential,← integral_sub hi hj]
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hp,
    Algebra.algebraMap_eq_smul_one]
  exact hu

end StrongAdditivity.IntegralProbe
