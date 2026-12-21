import StrongAdditivity.CycleMatchings
import StrongAdditivity.DiagonalLimit
import StrongAdditivity.FlagContinuous
import StrongAdditivity.FlagRegular
import StrongAdditivity.SixReduction

/-! # The two- and six-block inequalities from the regularized comparisons -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def CycleApprox (row col : Matching I) (K : I → Matrix B E ℂ) (C : CMatrix I) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
    ((cycleReg row col).tune t ht).Approximable (flagged a K) C

theorem scalar_of_cycle {row col : Matching I} {V : ReferenceIsometry I (B × E)}
    {C : CMatrix I} (hc : C.IsHermitian) (h : CycleApprox row col (columns V) C)
    (y : PureVector (I × (D × F))) :
    ∃ x : PureVector I, blockObjective V C y ≤ scalarObjective V C x := by
  obtain ⟨w,hw⟩ := pad_square V y
  rw [← hw, ← J₀_eq]
  simp_rw [← Jscalar_eq]
  apply remove_flags
  intro a ha ha'
  exact (cycleReg row col).remove_penalty ((columns_orthogonal V).flag ha.le ha') hc
    (h a ha ha') (blocks w) (blocks_unit w)

def PairApprox : Prop :=
  ∀ {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (V : ReferenceIsometry (Fin 2) (B × E)) (C : CMatrix (Fin 2)), C.IsHermitian →
    CycleApprox twoMatch twoMatch (columns V) C

def HexagonApprox : Prop :=
  ∀ d : Slot → ℝ, CycleApprox sixRow sixCol (columns sixIso) (diagC d)

theorem twoBlock_of_cycle (h : PairApprox) : TwoBlockEstimate := by
  intro B E D F _ _ _ _ _ _ _ _ V y C hc
  exact scalar_of_cycle hc (h V C hc) y

theorem sixBlock_of_cycle (h : HexagonApprox) : SixBlockEstimate := by
  intro D F _ _ _ _ y d
  exact scalar_of_cycle (diagC_herm d) (h d) y

end StrongAdditivity
