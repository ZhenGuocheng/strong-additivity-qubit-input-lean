import StrongAdditivity.CostRows
import StrongAdditivity.CostScheme

/-! # The formation entropy bound from two independent optimal ensembles -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {I : Type} [Fintype I]

theorem average_map (T : MatrixMap A B) (w : Law I) (X : I → CMatrix A) :
    ∑ i, w i • T (X i) = T (∑ i, w i • X i) := by
  change ∑ i, w i • (T.restrictScalars ℝ) (X i) = (T.restrictScalars ℝ) (∑ i, w i • X i)
  simp only [map_sum,map_smul]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem sum_B (w : Law I) (X : I → CMatrix (A × B)) :
    ∑ i, w i • partialTraceB (X i) = partialTraceB (∑ i, w i • X i) := by
  ext i j
  simp only [partialTraceB,Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem sum_A (w : Law I) (X : I → CMatrix (A × B)) :
    ∑ i, w i • partialTraceA (X i) = partialTraceA (∑ i, w i • X i) := by
  ext i j
  simp only [partialTraceA,Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mean_left (T : MatrixMap (A × B) C) (w : Law I) (X : I → State A) (Y : State B) :
    ∑ i, w i • T ((X i).prod Y).matrix = T ((w.mix X).prod Y).matrix := by
  rw [Law.mix_prod_left,Law.mix_matrix]
  exact average_map _ _ _

theorem mean_right (T : MatrixMap (A × B) C) (w : Law I) (X : State A) (Y : I → State B) :
    ∑ i, w i • T (X.prod (Y i)).matrix = T (X.prod (w.mix Y)).matrix := by
  rw [Law.mix_prod_right,Law.mix_matrix]
  exact average_map _ _ _

variable {ρ : State (A × B)} {τ : State (C × D)} {a : ℝ}

/-- Take two copies of a minimizing ensemble. The trace of an individual
output need not be one. The row and column averages have trace one. -/
theorem Scheme.formation (S : Scheme ρ τ a) : EF τ ≤ 2 * (EF ρ + a) := by
  obtain ⟨I,f,w,x,_,hρ,he⟩ := EF_attained ρ
  let X := fun i => (x i).state
  let Z := fun i j => S.T ((X i).prod (X j)).matrix
  let p := fun i j => (Z i j).trace.re
  have hz (i j) : (Z i j).PosSemidef :=
    MatrixMap.isCompletelyPositive_mapsPositive S.T S.cp _ ((X i).prod (X j)).pos
  choose V hv using fun i j => normalize S.output (hz i j)
  have hp (i j) : 0 ≤ p i j := (hz i j).trace_nonneg.1
  let Y := fun i => S.Φ.applyState (X i).marginalA
  rw [← S.local_eq.formation]
  refine (grid S.output w V p Y hp ?_ ?_ ?_).trans ?_
  · change ∑ i, w i • ∑ j, w j • ((Z i j).trace.re • (V i j).matrix) = _
    have hn (i j) : (Z i j).trace.re • (V i j).matrix = Z i j := hv i j
    simp_rw [hn]
    dsimp only [Z]
    simp_rw [mean_right]
    rw [mean_left,show w.mix X = ρ from hρ,S.value]
  · intro i
    have hs (j) : p i j • (V i j).marginalA.marginalA.matrix =
        partialTraceB (partialTraceB (Z i j)) := by
      rw [State.marginalA_matrix,State.marginalA_matrix,← smul_B,← smul_B]
      exact congrArg (fun M => partialTraceB (partialTraceB M)) (hv i j)
    simp_rw [hs]
    rw [sum_B,sum_B,show ∑ j, w j • Z i j = S.T ((X i).prod ρ).matrix from
      (mean_right S.T w (X i) X).trans (by rw [show w.mix X = ρ from hρ])]
    exact S.left (X i).matrix
  · intro j
    have hs (i) : p i j • (V i j).marginalB.marginalA.matrix =
        partialTraceB (partialTraceA (Z i j)) := by
      rw [State.marginalA_matrix,State.marginalB_matrix,← smul_B,← smul_A]
      exact congrArg (fun M => partialTraceB (partialTraceA M)) (hv i j)
    simp_rw [hs]
    rw [sum_B,sum_A,show ∑ i, w i • Z i j = S.T (ρ.prod (X j)).matrix from
      (mean_left S.T w X (X j)).trans (by rw [show w.mix X = ρ from hρ])]
    exact S.right (X j).matrix
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := w.mean_mono (f := fun i => entropy (Y i))
      (g := fun i => entropy (X i).marginalA + a) (fun i _ => Increase.single (Φ := S.Φ) S.bound (X i).marginalA)
    apply h.trans_eq
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,w.mean_const,show ∑ i, w i * entropy (X i).marginalA = EF ρ from he]

end MarginalCost

end StrongAdditivity
