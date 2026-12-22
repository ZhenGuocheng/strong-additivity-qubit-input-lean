import StrongAdditivity.TreeSpectral
import StrongAdditivity.GlobalComm
import StrongAdditivity.LogEnergy
import StrongAdditivity.TestBudget

/-! # A rapidly vanishing log-gap energy for every ordered pair -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

namespace TreeFrame
variable (T : w.TreeFrame v)

theorem logbins (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) (e f : I) :
    w.scale.Fast (fun j => logEnergy (T.basis e j) (logs w e j) (T.H f j)) := by
  let D := Set.Icc (-1:ℝ) 1
  let _ : Nonempty D := ⟨⟨0,by constructor <;> norm_num⟩⟩
  let F := fun (j : ℕ) (t : D) => flowEnergy (T.basis e j) (logs w e j) (T.H f j) t
  have he (a' : ℕ → D) : w.scale.Fast (fun j => F j (a' j)) := by
    let τ := fun j => (a' j).val
    have ht : BoundedFreq τ := ⟨1,fun j => abs_le.mpr (a' j).property⟩
    have hh := (T.globalcomm h ha hm hc e f ht).2.symm
    have hh' : w.scale.Fast (fun j =>
        HS (T.flowAt e τ j * T.H f j - T.H f j * T.flowAt e τ j)) := hh
    have hu : ∀ j, F j (a' j) =
        HS (T.flowAt e τ j * T.H f j - T.H f j * T.flowAt e τ j)^2 :=
      fun j => flowEnergy_eq (T.flow_diag e τ j) _
    simp_rw [hu,sq]
    exact hh'.mul hh'
  obtain ⟨z,hz,_,hu⟩ := uniform_majorant (X := fun _ => D) F he
  apply ((DecayScale.Moderate.const w.scale 12).mul_fast hz).of_bound
  filter_upwards [hu] with j hj
  rw [abs_of_nonneg (logEnergy_nonneg _ _ _)]
  exact logEnergy_bound (fun t ht => (le_abs_self _).trans (hj ⟨t,ht⟩))

end TreeFrame

end StrongAdditivity.Regulation.Samples
