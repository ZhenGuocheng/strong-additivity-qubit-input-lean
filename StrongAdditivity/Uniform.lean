import StrongAdditivity.CostDistance
import StrongAdditivity.Conditionals

/-! # A uniform modulus for the unregularized functional -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter
open scoped Topology

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def modulus (m d : ℕ) (L t : ℝ) :=
  afwContinuityModulus m t * Real.log 2 + afwContinuityModulus d t * Real.log 2 + 2 * L * t

theorem modulus_zero (m d : ℕ) (L : ℝ) : Tendsto (modulus m d L) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (((tendsto_afwContinuityModulus_nhdsWithin_zero_right m).mul_const (Real.log 2)).add
    ((tendsto_afwContinuityModulus_nhdsWithin_zero_right d).mul_const (Real.log 2))).add
    (h₀.const_mul (2 * L))
  simp only [zero_mul, mul_zero, zero_add] at h
  exact h

theorem blockObjective_uniform (V : ReferenceIsometry I (B × E)) {C : CMatrix I} {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ ρ : State I, |charge C ρ.matrix| ≤ L)
    (y z : PureVector (I × (D × F))) {t : ℝ}
    (ht : y.state.normalizedTraceDistance z.state ≤ t) :
    |blockObjective V C y - blockObjective V C z| ≤
      modulus (Fintype.card I) (Fintype.card B) L t := by
  have hi := abs_le.mp (extended_continuity (copyIso I) y z ht)
  have hb := abs_le.mp (extended_continuity V y z ht)
  have hm := abs_le.mp ((cost_marginal_distance hL hc y.state z.state).trans
    (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [blockObjective_conditional, blockObjective_conditional, modulus, abs_le]
  constructor <;> linarith

theorem blockObjective_bounded (V : ReferenceIsometry I (B × E)) {C : CMatrix I} {L : ℝ}
    (hc : ∀ ρ : State I, |charge C ρ.matrix| ≤ L) (y : PureVector (I × (D × F))) :
    |blockObjective V C y| ≤ Real.log (Fintype.card I) + Real.log (Fintype.card B) + L := by
  rw [blockObjective_conditional]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (conditional_abs _) (conditional_abs _))) (hc _))

/-- The bound is uniform over all rectangular block sizes. -/
theorem uniform_blocks (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      (y z : PureVector (I × (D × F))), y.state.normalizedTraceDistance z.state ≤ δ →
        |blockObjective V C y - blockObjective V C z| < ε := by
  obtain ⟨L, hL, hc⟩ := cost_bound C
  have ht := (modulus_zero (Fintype.card I) (Fintype.card B) L).eventually
    (gt_mem_nhds hε)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, htδ⟩ := (hp.and ht).exists
  refine ⟨δ, hδ, ?_⟩
  intro D F _ _ _ _ y z hyz
  exact (blockObjective_uniform V hL hc y z hyz).trans_lt htδ

end StrongAdditivity
