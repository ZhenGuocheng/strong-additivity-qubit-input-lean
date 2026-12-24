import StrongAdditivity.RepairTraceNorm
import StrongAdditivity.ParameterRanges

/-! # Geometric convergence of the repair in the sum of trace norms -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter Topology IntegralProbe
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]

theorem repair_trace_rate (u : Regulation I) (U : I → BasisU A) (H : I → CMatrix A)
    (hh : ∀ i, 0 ≤ H i) {R : ℝ} (hR : 2 < R) :
    let f := repairStep u.row.mate u.col.mate U H R⁻¹
    (∀ n : ℕ, ∀ i, 0 ≤ f^[n] 0 i) ∧
    ∃ Z, (∀ i, 0 ≤ Z i) ∧ f Z = Z ∧
      (∀ n : ℕ, totalNorm (f^[n] 0 - Z) ≤ (2/R)^n * totalNorm (0 - Z)) ∧
      Tendsto (fun n : ℕ => totalNorm (f^[n] 0 - Z)) atTop (𝓝 0) := by
  intro f
  obtain ⟨hi,Z,hz,_,he⟩ := repair_all u.row.mate u.col.mate U H hh hR
  have hf : f Z = Z := funext fun i => (he i).symm
  have hp : 0 < R := by linarith
  have hx : 0 ≤ 2/R := by positivity
  have hu : 2/R < 1 := (div_lt_one hp).mpr hR
  have step (X : I → CMatrix A) :
      totalNorm (f X - Z) ≤ 2/R * totalNorm (X - Z) := by
    have hs : f X - Z = linearRepair u U R⁻¹ (X - Z) := by
      have h' : f X - f Z = linearRepair u U R⁻¹ (X - Z) := by
        funext i
        dsimp only [Pi.sub_apply,f,repairStep,linearRepair]
        rw [add_sub_add_left_eq_sub,← smul_sub,add_sub_add_comm,← outFrame_sub,← inFrame_sub]
      rwa [hf] at h'
    rw [hs,div_eq_mul_inv]
    exact repair_contraction u U (inv_pos.mpr hp).le _
  have rate (n : ℕ) : totalNorm (f^[n] 0 - Z) ≤ (2/R)^n * totalNorm (0 - Z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih hx)
  refine ⟨hi,Z,hz,hf,rate,?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hx hu).mul_const (totalNorm (0-Z))
  rw [zero_mul] at ht
  exact squeeze_zero (fun n => Finset.sum_nonneg fun i _ => traceNorm_nonneg _) rate ht

end StrongAdditivity.Paper
