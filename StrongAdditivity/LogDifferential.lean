import StrongAdditivity.ParallelIntegral
import StrongAdditivity.PenaltyGradient
import StrongAdditivity.LogPairing
import StrongAdditivity.ResolventGap
import StrongAdditivity.HilbertSchmidt

/-! # A matrix-valued integral for the logarithm derivative and its increments -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

def logField (X D : CMatrix A) (t : ℝ) := logRes X t * D * logRes X t
def logDifferential (X D : CMatrix A) := ∫ t in Ioc 0 1, logField X D t

theorem res_cont (hx : X.PosDef) : ContinuousOn (logRes X) (Icc 0 1) :=
  inverse_continuous (f := logBlend X) (by unfold logBlend; fun_prop)
    (fun _ ht => logBlend_pd hx ht)

theorem field_int (hx : X.PosDef) (D : CMatrix A) :
    IntegrableOn (logField X D) (Ioc 0 1) :=
  (((res_cont hx).mul continuousOn_const).mul (res_cont hx)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem diff_int (hx : X.PosDef) (hy : Y.PosDef) :
    IntegrableOn (resDiff X Y) (Ioc 0 1) :=
  (((res_cont hy).mul continuousOn_const).mul (res_cont hx)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

omit [DecidableEq A] in
theorem pair_ext (h : ∀ P, trPair X P = trPair Y P) : X = Y := by
  apply sub_eq_zero.mp
  apply (HS_zero_iff _).mp
  apply sq_eq_zero_iff.mp
  rw [HS_sq,hsSq,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
  exact sub_eq_zero.mpr (h (X-Y)ᴴ)

theorem log_difference (hx : X.PosDef) (hy : Y.PosDef) :
    (∫ t in Ioc 0 1, resDiff X Y t) = cfc Real.log Y - cfc Real.log X := by
  apply pair_ext
  intro P
  change pairing P _ = _
  rw [← (pairing P).integral_comp_comm (diff_int hx hy),trPair_comm _ P]
  have h := (avg_log_diff hy hx P).value
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  exact (integral_congr_ae (Eventually.of_forall fun t => trPair_comm (resDiff X Y t) P)).trans h

theorem differential_add (hx : X.PosDef) (D H : CMatrix A) :
    logDifferential X (D+H) = logDifferential X D + logDifferential X H := by
  rw [logDifferential,logDifferential,logDifferential,← integral_add (field_int hx D) (field_int hx H)]
  simp only [logField,Matrix.mul_add,Matrix.add_mul]

theorem differential_smul (X D : CMatrix A) (r : ℝ) :
    logDifferential X (r • D) = r • logDifferential X D := by
  simp only [logDifferential,logField,Matrix.mul_smul,Matrix.smul_mul,integral_smul]

theorem differential_mono (hx : X.PosDef) (h : D ≤ H) :
    logDifferential X D ≤ logDifferential X H := by
  apply integral_mono_ae (field_int hx D) (field_int hx H)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hm := conj_mono h (logRes X t)
  rwa [(logRes_pd hx ⟨ht.1.le,ht.2⟩).isHermitian.eq] at hm

end StrongAdditivity.IntegralProbe
