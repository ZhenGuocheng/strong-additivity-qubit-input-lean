import StrongAdditivity.CornerProduct
import StrongAdditivity.FixedMarginal

/-! # A convex-roof estimate using three aggregate probabilities -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem corner_roof (ρ : State (Tri × (B × E)))
    (hs : ∀ x ∈ supp ρ, CornerProduct x) :
    EF (liftState (register corner.frame B E) ρ) ≤
      signal corner.frame.outputChannel (rootKet (diagProb ρ.marginalA)) := by
  obtain ⟨J,hJ,w,x,hw,he,hx⟩ := fixed_marginal ρ (by simp [Tri])
  let W := register corner.frame B E
  have hk (j : J) : (x j).amp ∈ supp ρ := by
    rw [← he]
    exact w.ket_mem_mix x (hw j)
  have ht (j : J) : ent (liftKet W (x j)) =
      signal corner.frame.outputChannel (rootKet (diagProb ρ.marginalA)) := by
    rw [← hx j]
    exact ent_corner (x j) (hs _ (hk j))
  have hb := EF_le_mean w (fun j => liftKet W (x j))
  change EF _ ≤ ∑ j, w j * ent (liftKet W (x j)) at hb
  simp_rw [ht, w.mean_const, liftKet_state] at hb
  rw [← lift_mix, he] at hb
  exact hb

theorem corner_pure (h₆ : SixBlockEstimate)
    (z : PureVector ((Tri × (B × E)) × (D × F)))
    (hs : ∀ x ∈ supp z.state.marginalA, CornerProduct x) :
    PureBound ((register corner.frame B E).applyPureVector z) := by
  have h := corner_bound h₆ (withRegisters z)
  rw [FilteredBound, register_prob] at h
  rw [PureBound, apply_left, apply_right, register_joint]
  exact (add_le_add (corner_roof _ hs) (register_retained z)).trans h

end StrongAdditivity
