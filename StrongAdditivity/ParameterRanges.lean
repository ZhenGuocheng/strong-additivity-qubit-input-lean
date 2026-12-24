import StrongAdditivity.ShearGram
import StrongAdditivity.RepairFixedPoint

/-! # Gram bounds for all flag parameters and repair at every radius above two -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

section ProbeLower

open StrongAdditivity.IntegralProbe
variable {I : Type} [Fintype I] [DecidableEq I] {i k : I} {a : ℝ}

/-- Use the parameter a from the paper, even when 1/4 < a ≤ 1/2. -/
theorem probe_lower (h : i ≠ k) (z : Parameter) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    Lower (rowMap h z).K a ∧ Lower (colMap h z).K a :=
  ⟨Lower.weaken (separate_lower h (row_zero z)) (by linarith),
    right_lower (R := root z) h (spot_zero _ _) ha
      (by rw [root_gram]; exact correlation_lower z ha')
      (column_gram z false) (column_gram z true)⟩

end ProbeLower

section Repair

open scoped Matrix.Norms.L2Operator NNReal
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]

/-- Existence, positivity and convergence from zero for every R > 2. -/
theorem repair_all (r c : I → I) (U : I → BasisU A) (H : I → CMatrix A)
    (hh : ∀ i, 0 ≤ H i) {R : ℝ} (hR : 2 < R) :
    (∀ n : ℕ, ∀ i, 0 ≤ (repairStep r c U H R⁻¹)^[n] 0 i) ∧
    ∃ Z : I → CMatrix A, (∀ i, 0 ≤ Z i) ∧
      Tendsto (fun n => (repairStep r c U H R⁻¹)^[n] 0) atTop (𝓝 Z) ∧
      ∀ i, Z i = H i + R⁻¹ • (Z (r i) + outFrame (U i) (inFrame (U (c i)) (Z (c i)))) := by
  have h : 0 < R := by linarith
  have ht := (inv_pos.mpr h).le
  let f := repairStep r c U H R⁻¹
  have hc : 2*R⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one h]; exact hR
  have hf : ContractingWith (⟨2*R⁻¹,by positivity⟩ : ℝ≥0) f :=
    ⟨hc, LipschitzWith.of_dist_le_mul (repair_distance r c U H ht)⟩
  let Z := ContractingWith.fixedPoint f hf
  have hl : Tendsto (fun n => f^[n] 0) atTop (𝓝 Z) := hf.tendsto_iterate_fixedPoint 0
  have hn (n : ℕ) (i) : 0 ≤ f^[n] 0 i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact add_nonneg (hh i) (smul_nonneg ht (add_nonneg (ih _)
        (outFrame_nonneg _ (inFrame_nonneg _ (ih _)))))
  refine ⟨hn, Z, fun i => ?_, hl, fun i => congrFun hf.fixedPoint_isFixedPt.symm i⟩
  exact ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hl)
    (Eventually.of_forall fun n => hn n i)

end Repair

end StrongAdditivity.Paper
