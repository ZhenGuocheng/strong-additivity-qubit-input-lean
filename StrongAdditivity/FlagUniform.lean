import StrongAdditivity.PaperContinuity
import StrongAdditivity.FlagDistance
import StrongAdditivity.FlagLimit

/-! # Conditional-entropy continuity for the invertibility flag -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Kronecker
variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {a : ℝ}
open Filter Topology

def flagError (d : ℕ) (a : ℝ) :=
  Paper.continuityBound d (√(2*a))

theorem flagError_limit (d : ℕ) :
    Tendsto (flagError d) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => √(2*a)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · have hm : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero,Real.sqrt_zero] using (hm.const_mul 2).sqrt
    · have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
      filter_upwards [hp] with a ha
      exact Real.sqrt_pos.mpr (mul_pos two_pos ha)
  exact (Paper.continuity_limit d).comp ht

theorem conditional_change (ρ σ : State (B × D)) {t : ℝ}
    (ht : ρ.normalizedTraceDistance σ ≤ t) :
    |conditional ρ - conditional σ| ≤ Paper.continuityBound (Fintype.card B) t := by
  exact (Paper.conditional_continuity ρ σ).trans
    (Paper.continuity_mono _ (State.normalizedTraceDistance_nonneg ρ σ) ht)

theorem OrthogonalMap.flag_uniform (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (C : CMatrix I) {Y : I → Matrix D F ℂ}
    (hy : tupleMass Y = 1) :
    |J₀ (flagged a K) C Y - J₀ K C Y| ≤ flagError (Fintype.card (Option I × B)) a := by
  let y := pack Y hy
  have hd := conditional_change _ _ (hk.flag_distance ha ha' y)
  rw [← J₀_flag_zero K C Y,← (hk.flag ha ha').columns_iso,
    ← (hk.flag le_rfl zero_le_one).columns_iso,← blocks_pack Y hy,
    J₀_eq,J₀_eq,blockObjective_conditional,blockObjective_conditional,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hd

end StrongAdditivity
