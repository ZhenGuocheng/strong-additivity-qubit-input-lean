import StrongAdditivity.Holevo

/-! # The single-use Holevo quantity on channel products -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B C D E F G H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem outputRoof_subadd_lift (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (ρ : State A) (σ : State C) :
    outputRoof (V.outputChannel.prod W.outputChannel) (ρ.prod σ) ≤
      outputRoof V.outputChannel ρ + outputRoof W.outputChannel σ := by
  rw [msw_parallel, msw_roof, msw_roof]
  unfold liftState
  rw [iso_prod, Channel.applyState_prod]
  exact EF_subadditive _ _

theorem outputRoof_subadd (Φ : Channel A B) (Ψ : Channel C D) (ρ : State A) (σ : State C) :
    outputRoof (Φ.prod Ψ) (ρ.prod σ) ≤ outputRoof Φ ρ + outputRoof Ψ σ := by
  have h := outputRoof_subadd_lift Φ.krausStinespring Ψ.krausStinespring ρ σ
  rwa [Channel.krausStinespring_outputChannel, Channel.krausStinespring_outputChannel] at h

theorem fixedChi_superadd (Φ : Channel A B) (Ψ : Channel C D) (ρ : State A) (σ : State C) :
    fixedChi Φ ρ + fixedChi Ψ σ ≤ fixedChi (Φ.prod Ψ) (ρ.prod σ) := by
  unfold fixedChi
  rw [Channel.applyState_prod, entropy_prod]
  linarith [outputRoof_subadd Φ Ψ ρ σ]

theorem chi_superadd [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D) :
    chi Φ + chi Ψ ≤ chi (Φ.prod Ψ) := by
  obtain ⟨ρ, hr⟩ := chi_attained Φ
  obtain ⟨σ, hs⟩ := chi_attained Ψ
  rw [← hr, ← hs]
  exact (fixedChi_superadd Φ Ψ ρ σ).trans (fixed_le_chi _ _)

theorem StrongChannel.chi_add {Φ : Channel A B} [Nonempty A] [Nonempty C]
    (h : StrongChannel Φ) (Ψ : Channel C D) : chi (Φ.prod Ψ) = chi Φ + chi Ψ := by
  refine le_antisymm (chi_le_of_fixed _ ?_) (chi_superadd Φ Ψ)
  exact fun τ => (h.fixed_le Ψ τ).trans (add_le_add (fixed_le_chi _ _) (fixed_le_chi _ _))

theorem SameChannel.rate_eq {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    (h : SameChannel Φ Ψ e f) {I : Type} [Fintype I] (w : Law I) (x : I → State A) :
    rate Φ w x = rate Ψ w (fun i => (x i).reindex e) := by
  unfold rate
  rw [← Law.mix_reindex]
  simp_rw [← h.applyState, entropy_reindex]

theorem SameChannel.chi_le {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    [Nonempty A] (h : SameChannel Φ Ψ e f) : chi Φ ≤ chi Ψ := by
  apply chi_le_of_fixed
  intro ρ
  obtain ⟨J, inst, w, x, _, hr⟩ := fixed_attained Φ ρ
  rw [← hr, h.rate_eq]
  exact rate_le_chi _ _ _

theorem SameChannel.chi_eq {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    [Nonempty A] [Nonempty C] (h : SameChannel Φ Ψ e f) : chi Φ = chi Ψ :=
  h.chi_le.antisymm h.symm.chi_le

theorem SameChannel.prod {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    {N : Channel E F} {M : Channel G H} {u : E ≃ G} {v : F ≃ H}
    (h : SameChannel Φ Ψ e f) (k : SameChannel N M u v) :
    SameChannel (Φ.prod N) (Ψ.prod M) (e.prodCongr u) (f.prodCongr v) := by
  suffices hl : (relabelMap (f.prodCongr v)).comp (Φ.prod N).map =
      (Ψ.prod M).map.comp (relabelMap (e.prodCongr u)) from fun X => DFunLike.congr_fun hl X
  apply map_ext_prod
  intro X Y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Channel.prod_map_kronecker, relabel_prod,
    relabel_prod, Channel.prod_map_kronecker, h, k]

theorem same_self (Φ : Channel A B) : SameChannel Φ Φ (Equiv.refl A) (Equiv.refl B) :=
  fun _ => rfl

theorem chi_unit : chi Channel.unit.{0,0} = 0 := by
  refine le_antisymm (chi_le_of_fixed _ ?_) (chi_nonneg _)
  intro ρ
  have hr : 0 ≤ outputRoof Channel.unit.{0,0} ρ :=
    le_roof_of_support (signal_continuous _) ρ fun _ _ => entropy_nonneg _
  rw [fixedChi, entropy, State.vonNeumann_punit_eq_zero, zero_mul]
  exact sub_le_self _ hr

variable [Nonempty A] [Nonempty C] [Nonempty E]

theorem chi_comm (Φ : Channel A B) (Ψ : Channel C D) :
    chi (Φ.prod Ψ) = chi (Ψ.prod Φ) := (same_prod_comm Φ Ψ).chi_eq

theorem chi_assoc (Φ : Channel A B) (Ψ : Channel C D) (Θ : Channel E F) :
    chi ((Φ.prod Ψ).prod Θ) = chi (Φ.prod (Ψ.prod Θ)) := (same_prod_assoc Φ Ψ Θ).chi_eq

theorem chi_exchange (Φ : Channel A B) (Ψ : Channel C D) (Θ : Channel E F) :
    chi (Φ.prod (Ψ.prod Θ)) = chi (Ψ.prod (Φ.prod Θ)) := by
  rw [← chi_assoc, ← chi_assoc]
  exact ((same_prod_comm Φ Ψ).prod (same_self Θ)).chi_eq

theorem chi_unit_left (Φ : Channel A B) : chi (Channel.unit.{0,0}.prod Φ) = chi Φ := by
  rw [(strongChannel_dim_one _ (by simp)).chi_add, chi_unit, zero_add]

theorem chi_unit_right (Φ : Channel A B) : chi (Φ.prod Channel.unit.{0,0}) = chi Φ := by
  rw [chi_comm, chi_unit_left]

end StrongAdditivity
