import StrongAdditivity.ChannelSymmetry
import StrongAdditivity.Conditionals

/-! # Entropy increase with an arbitrary untouched reference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {a b : ℝ} {Φ : Channel A A} {Ψ : Channel B B}

/-- The bound must be uniform over every reference dimension. -/
def Increase (Φ : Channel A A) (a : ℝ) : Prop :=
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : State (A × C)),
    entropy ((Φ.prod (Channel.idChannel C)).applyState ω) ≤ entropy ω + a

theorem identities (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    (Channel.idChannel A).prod (Channel.idChannel B) = Channel.idChannel (A × B) := by
  apply channel_ext
  apply map_ext_prod
  intro X Y
  rw [Channel.prod_map_kronecker]
  simp only [Channel.idChannel_map_eq_linearMap_id, LinearMap.id_apply]

theorem identity (A : Type) [Fintype A] [DecidableEq A] :
    Increase (Channel.idChannel A) 0 := by
  intro C _ _ ω
  rw [identities,State.idChannel_applyState,add_zero]

theorem Increase.single (h : Increase Φ a) (ρ : State A) :
    entropy (Φ.applyState ρ) ≤ entropy ρ + a := by
  have hk := h (ρ.prod (State.unit : State PUnit.{1}))
  rw [Channel.applyState_prod,State.idChannel_applyState,entropy_prod,entropy_prod] at hk
  linarith

theorem Increase.extendRight (h : Increase Φ a) (Y : State (A × B)) (N : Channel B B)
    (hr : ∀ Z : State (B × A),
      entropy ((N.prod (Channel.idChannel A)).applyState Z) ≤ entropy Z + b) :
    entropy ((Φ.prod N).applyState Y) ≤ entropy Y + (a+b) := by
  let X := (Φ.prod (Channel.idChannel B)).applyState Y
  have he := apply_prod_comp (Channel.idChannel A) N Φ (Channel.idChannel B) Y
  have hi : (Channel.idChannel A).comp Φ = Φ := by
    apply channel_ext
    change (Channel.idChannel A).map.comp Φ.map = _
    rw [Channel.idChannel_map_eq_linearMap_id,LinearMap.id_comp]
  have hj : N.comp (Channel.idChannel B) = N := by
    apply channel_ext
    change N.map.comp (Channel.idChannel B).map = _
    rw [Channel.idChannel_map_eq_linearMap_id,LinearMap.comp_id]
  rw [hi,hj] at he
  rw [he]
  have ht := hr (flip X)
  rw [← channel_flip,flip,flip,entropy_reindex,entropy_reindex] at ht
  have hx : entropy X ≤ entropy Y + a := h Y
  exact ht.trans (by rw [← add_assoc]; exact add_le_add hx le_rfl)

theorem Increase.product (h : Increase Φ a) (g : Increase Ψ b) :
    Increase (Φ.prod Ψ) (a+b) := by
  intro C _ _ ω
  let e := Equiv.prodAssoc A B C
  have hr (Z : State ((B × C) × A)) :
      entropy (((Ψ.prod (Channel.idChannel C)).prod (Channel.idChannel A)).applyState Z) ≤
        entropy Z + b := by
    rw [← entropy_reindex _ (Equiv.prodAssoc B C A),
      (same_prod_assoc Ψ _ _).applyState,identities]
    exact (g _).trans_eq (by rw [entropy_reindex])
  rw [← entropy_reindex _ e,(same_prod_assoc Φ Ψ _).applyState]
  exact (h.extendRight _ _ hr).trans_eq (by rw [entropy_reindex])

end MarginalCost

end StrongAdditivity
