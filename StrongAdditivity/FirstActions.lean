import StrongAdditivity.AverageDerivative
import StrongAdditivity.BorelPairings
import StrongAdditivity.ModelCost

/-! # Moving the two gradient equations through the row and column actions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {S : GainMap I}
variable [Nonempty I] [Nonempty A] {Y N W : I → CMatrix A} {c l r : ℝ}
    {F : Average I} {M : CMatrix I}
    (h : Functional (Active u B E a p) F) (g : LogBounds (Active u B E a p) Y l r)
    (ha : Actions u Y N W c) (hm : LinkedCost u.row u.col M)
include h g ha hm

theorem first_row (Z : I → CMatrix A) :
    firstForm F M Y (act (adjBlocks N) Z) =
      2 * (F (fun S => ip (combine S.K Z) (S.rightLog Y (act N Y))) -
        costPair M (act N Y) Z) := by
  rw [firstForm,ha.cost_N hm,mul_sub,← h.scale]
  refine congrArg (fun t => t - 2 * costPair M (act N Y) Z)
    (h.congr (Test.vel _ _ _) ((g.right_test _ _).scale _) ?_)
  rintro S ⟨_,hs⟩
  obtain ⟨R,hr,_⟩ := hs.row.lift ha.pos.le ha.row ha.normN
  exact (S.right_velocity Y Z hr).symm

theorem first_col (Z : I → CMatrix A) :
    firstForm F M Y (revAct (adjBlocks W) Z) =
      2 * (F (fun S => ip (combine S.K Z) (S.leftLog Y (revAct W Y))) -
        costPair M (revAct W Y) Z) := by
  rw [firstForm,ha.cost_W hm,mul_sub,← h.scale]
  refine congrArg (fun t => t - 2 * costPair M (revAct W Y) Z)
    (h.congr (Test.vel _ _ _) ((g.left_test _ _).scale _) ?_)
  rintro S ⟨_,hs⟩
  obtain ⟨R,hr,_⟩ := hs.col.lift ha.pos.le ha.col ha.normW
  exact (S.left_velocity Y Z hr).symm

omit ha hm [Nonempty I] [Nonempty A] in
theorem left_replacement (D T Z : I → CMatrix A) :
    |F (fun S => ip (combine S.K Z) (S.leftLog Y D)) -
      F (fun S => ip (combine S.K Z) (S.leftLog Y T))| ≤
      √(tupleMass Z) * (l * √(tupleMass (D - T))) * mass F := by
  apply h.compare (g.left_test _ _) (g.left_test _ _)
  intro S hs
  rw [← ip_sub,← GainMap.leftLog_sub]
  exact (ip_bound _ _).trans (mul_le_mul (S.orthogonal.HS_le S.bounded Z)
    (g.left S hs _) (HS_nonneg _) (Real.sqrt_nonneg _))

omit ha hm [Nonempty I] [Nonempty A] in
theorem residual_pair (D Z : I → CMatrix A) :
    F (fun S => ip (combine S.K Z) (S.residual Y D)) =
      F (fun S => ip (combine S.K Z) (S.leftLog Y D)) -
      F (fun S => ip (combine S.K Z) (S.rightLog Y D)) := by
  simp_rw [GainMap.residual_eq,ip_sub]
  exact h.sub (g.left_test _ _) (g.right_test _ _)

end StrongAdditivity.IntegralProbe
