import StrongAdditivity.Isometry
import StrongAdditivity.Branches
import StrongAdditivity.EntropyBounds

/-!
# Output entropy and the Matsumoto–Shimono–Winter identity

The minimum is over *all* density matrices. Compactness and entropy concavity
prove that some pure input attains it. The fixed-average optimization is a
different convex roof. Its equality with entanglement of formation is proved
in both directions, using the exact support of the lifted state.
-/

noncomputable section
namespace StrongAdditivity
open QIT Set

variable {A B C D E I : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype I]

def signal (Φ : Channel A B) (x : PureVector A) := entropy (Φ.applyState x.state)

theorem signal_continuous (Φ : Channel A B) : Continuous (signal Φ) :=
  entropy_continuous.comp (Φ.applyState_continuous.comp PureVector.state_continuous)

def Smin (Φ : Channel A B) : ℝ := sInf (range fun ρ => entropy (Φ.applyState ρ))

theorem Smin_le (Φ : Channel A B) (ρ : State A) : Smin Φ ≤ entropy (Φ.applyState ρ) := by
  refine csInf_le ⟨0, ?_⟩ (mem_range_self ρ)
  rintro _ ⟨σ, rfl⟩
  exact entropy_nonneg _

theorem mean_output_le (Φ : Channel A B) (w : Law I) (x : I → State A) :
    ∑ i, w i * entropy (Φ.applyState (x i)) ≤ entropy (Φ.applyState (w.mix x)) := by
  rw [Law.mix_channel]
  exact entropy_concave w (fun i => Φ.applyState (x i))

/-- Fixed-average minimum of the mean output entropy. -/
def outputRoof (Φ : Channel A B) (ρ : State A) := roof (signal Φ) ρ

theorem outputRoof_le (Φ : Channel A B) (ρ : State A) :
    outputRoof Φ ρ ≤ entropy (Φ.applyState ρ) := by
  have h := (roof_le_mean (signal_continuous Φ) (spectrumLaw ρ) (eigenket ρ)).trans
    (mean_output_le Φ (spectrumLaw ρ) (fun i => (eigenket ρ i).state))
  rwa [spectral_mix] at h

@[simp] theorem outputRoof_pure (Φ : Channel A B) (x : PureVector A) :
    outputRoof Φ x.state = signal Φ x := by
  apply roof_pure (signal_continuous Φ)
  intro y z h
  rw [signal, signal, h]

theorem Smin_le_roof (Φ : Channel A B) (ρ : State A) : Smin Φ ≤ outputRoof Φ ρ :=
  le_roof_of_support (signal_continuous Φ) ρ fun x _ => Smin_le Φ x.state

theorem le_Smin_of_pure [Nonempty A] (Φ : Channel A B) {c : ℝ}
    (h : ∀ x : PureVector A, c ≤ entropy (Φ.applyState x.state)) : c ≤ Smin Φ := by
  unfold Smin
  apply le_csInf ⟨_, mem_range_self (basisKet (Classical.arbitrary A)).state⟩
  rintro _ ⟨ρ, rfl⟩
  exact (le_roof_of_support (signal_continuous Φ) ρ (fun x _ => h x)).trans (outputRoof_le Φ ρ)

theorem pure_minimizer [Nonempty A] (Φ : Channel A B) :
    ∃ x : PureVector A, entropy (Φ.applyState x.state) = Smin Φ := by
  have hn : (univ : Set (PureVector A)).Nonempty :=
    ⟨basisKet (Classical.arbitrary A), mem_univ _⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn hn (signal_continuous Φ).continuousOn
  exact ⟨x, (le_Smin_of_pure Φ fun y => hx (mem_univ y)).antisymm (Smin_le Φ x.state)⟩

theorem Smin_product_le [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) ≤ Smin Φ + Smin Ψ := by
  obtain ⟨x, hx⟩ := pure_minimizer Φ
  obtain ⟨y, hy⟩ := pure_minimizer Ψ
  have h := Smin_le (Φ.prod Ψ) (x.state.prod y.state)
  rwa [Channel.applyState_prod, entropy_prod, hx, hy] at h

theorem failure_iff [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) ≠ Smin Φ + Smin Ψ ↔
      ∃ z : PureVector (A × C), entropy ((Φ.prod Ψ).applyState z.state) < Smin Φ + Smin Ψ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := pure_minimizer (Φ.prod Ψ)
    exact ⟨z, hz.trans_lt ((Smin_product_le Φ Ψ).lt_of_ne h)⟩
  · rintro ⟨z, hz⟩
    exact ((Smin_le _ z.state).trans_lt hz).ne

theorem signal_eq_ent (V : ReferenceIsometry A (B × E)) (x : PureVector A) :
    signal V.outputChannel x = ent (liftKet V x) := by
  rw [signal, output_eq_left, ent, liftKet_state]

/-- Both directions of the isometric transport of the convex roof. -/
theorem msw_roof (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    outputRoof V.outputChannel ρ = EF (liftState V ρ) := by
  apply le_antisymm
  · obtain ⟨J, inst, w, y, hw, he, ht⟩ := EF_attained (liftState V ρ)
    obtain ⟨x, hx, _, hy⟩ := pullback_ensemble V ρ w y hw he
    have h := roof_le_mean (signal_continuous V.outputChannel) w x
    rw [hx] at h
    simp_rw [signal_eq_ent, hy, ent] at h
    exact h.trans_eq ht
  · obtain ⟨J, inst, w, x, _, he, ht⟩ := roof_attained (signal_continuous V.outputChannel) ρ
    have h := EF_le_mean w (fun i => liftKet V (x i))
    change EF _ ≤ ∑ i, w i * ent (liftKet V (x i)) at h
    simp_rw [← signal_eq_ent, liftKet_state] at h
    rw [← lift_mix, he, ht] at h
    exact h

theorem Smin_le_lift_EF (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    Smin V.outputChannel ≤ EF (liftState V ρ) :=
  (Smin_le_roof V.outputChannel ρ).trans_eq (msw_roof V ρ)

/-- Holevo information at fixed average input, in nats. -/
def fixedChi (Φ : Channel A B) (ρ : State A) := entropy (Φ.applyState ρ) - outputRoof Φ ρ

theorem msw (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    fixedChi V.outputChannel ρ = entropy (liftState V ρ).marginalA - EF (liftState V ρ) := by
  rw [fixedChi, output_eq_left, msw_roof]

end StrongAdditivity
