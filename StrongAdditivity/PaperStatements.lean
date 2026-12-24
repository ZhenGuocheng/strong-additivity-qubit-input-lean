import StrongAdditivity.OperationalResults
import StrongAdditivity.SingletCost
import StrongAdditivity.WitnessResults

/-! # Theorem 1 and Corollaries 2–5 in spectral and ensemble notation -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

section Definitions

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def spectral (ρ : State A) : ℝ :=
  -∑ i, ρ.pos.isHermitian.eigenvalues i * Real.log (ρ.pos.isHermitian.eigenvalues i)

def formationValues (ρ : State (B × E)) : Set ℝ :=
  {v | ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (x : I → PureVector (B × E)),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∑ i, p i • (x i).state.matrix) = ρ.matrix ∧
    (∑ i, p i * spectral (x i).state.marginalA) = v}

theorem formation_min (ρ : State (B × E)) : IsLeast (formationValues ρ) (EF ρ) := by
  constructor
  · obtain ⟨I, fi, w, x, _, hm, hv⟩ := EF_attained ρ
    refine ⟨I, fi, w.weight, x, w.nonneg, w.sum, ?_, ?_⟩
    · exact (w.mix_matrix (fun i => (x i).state)).symm.trans (congrArg State.matrix hm)
    · simpa only [entropy_spectral, spectral] using hv
  · rintro v ⟨I, fi, p, x, hp, ht, he, rfl⟩
    let w : Law I := ⟨p, hp, ht⟩
    have hw : w.mix (fun i => (x i).state) = ρ := State.ext he
    have h := EF_le_mean w x
    rw [hw] at h
    simp only [entropy_spectral] at h
    exact h

def form (ρ : State (B × E)) := sInf (formationValues ρ)

theorem form_eq (ρ : State (B × E)) : form ρ = EF ρ := (formation_min ρ).csInf_eq

def ranks (ρ : State (B × E)) :=
  ρ.matrix.rank ≤ 2 ∨
    ∀ v ∈ LinearMap.range ρ.matrix.mulVecLin, v ≠ 0 →
      (Matrix.of fun i j => v (i,j)).rank ≤ 2

theorem ranks_iff (ρ : State (B × E)) : ranks ρ ↔ Eligible ρ := by
  unfold ranks Eligible
  apply or_congr_right
  constructor
  · intro h v hv
    by_cases e : v = 0
    · subst v
      change (0 : Matrix B E ℂ).rank ≤ 2
      simp
    exact h v hv e
  · exact fun h v hv _ => h v hv

theorem theorem_one (ω : State ((B × E) × (D × F))) (h : ranks ω.marginalA) :
    form ω.marginalA + form ω.marginalB ≤
      form (ω.reindex (Equiv.prodProdProdComm B E D F)) := by
  simp only [form_eq]
  exact strong_eligible ω ((ranks_iff _).mp h)

def minOut (Φ : Channel A B) := sInf (Set.range (fun ρ => spectral (Φ.applyState ρ)))

theorem min_eq (Φ : Channel A B) : minOut Φ = Smin Φ := by
  simp only [minOut, Smin, spectral, entropy_spectral]

theorem pure_min [Nonempty A] (Φ : Channel A B) :
    IsLeast (Set.range (fun x : PureVector A => spectral (Φ.applyState x.state))) (minOut Φ) := by
  rw [min_eq]
  constructor
  · obtain ⟨x,h⟩ := pure_minimizer Φ
    exact ⟨x, (entropy_spectral _).symm.trans h⟩
  · rintro _ ⟨x,rfl⟩
    exact (Smin_le Φ x.state).trans_eq (entropy_spectral _)

theorem cor_two [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ ∀ x : PureVector A, (Φ.applyState x.state).matrix.rank ≤ 2) :
    minOut (Φ.prod Ψ) = minOut Φ + minOut Ψ := by
  simp only [min_eq]
  exact corollary_two Φ Ψ h

theorem cor_three (ρ : State (B × E)) (σ : State (D × F)) (h : ranks ρ) :
    form ((ρ.prod σ).reindex (Equiv.prodProdProdComm B E D F)) = form ρ + form σ := by
  simp only [form_eq]
  exact corollary_three ρ ((ranks_iff _).mp h) σ

def singletNats (ρ : State (B × E)) := Preparation.singletCost ρ * Real.log 2

theorem cor_four (ρ : State (B × E)) (σ : State (D × F)) (h : ranks ρ) :
    singletNats ρ = form ρ ∧
    singletNats ((ρ.prod σ).reindex (Equiv.prodProdProdComm B E D F)) =
      form ρ + singletNats σ := by
  simp only [form_eq, singletNats, Preparation.singlet_nats]
  exact corollary_four_operational ρ ((ranks_iff _).mp h) σ

theorem cor_four_extension (ω : State ((B × E) × (D × F))) (h : ranks ω.marginalA) :
    form ω.marginalA + singletNats ω.marginalB ≤
      singletNats (ω.reindex (Equiv.prodProdProdComm B E D F)) := by
  simp only [form_eq, singletNats, Preparation.singlet_nats]
  exact corollary_four_correlated_operational ω ((ranks_iff _).mp h)

def fixedValues (Φ : Channel A B) (τ : State A) : Set ℝ :=
  {v | ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (σ : I → State A),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∑ i, p i • (σ i).matrix) = τ.matrix ∧
    spectral (Φ.applyState τ) - (∑ i, p i * spectral (Φ.applyState (σ i))) = v}

theorem fixed_max (Φ : Channel A B) (τ : State A) :
    IsGreatest (fixedValues Φ τ) (fixedChi Φ τ) := by
  constructor
  · obtain ⟨I, fi, w, x, hm, hv⟩ := fixed_attained Φ τ
    refine ⟨I, fi, w.weight, fun i => (x i).state, w.nonneg, w.sum, ?_, ?_⟩
    · exact (w.mix_matrix (fun i => (x i).state)).symm.trans (congrArg State.matrix hm)
    · rw [rate, hm] at hv
      simpa only [entropy_spectral, spectral] using hv
  · rintro v ⟨I, fi, p, σ, hp, ht, he, rfl⟩
    let w : Law I := ⟨p, hp, ht⟩
    have hw : w.mix σ = τ := State.ext he
    have h := rate_le_fixed Φ w σ
    rw [rate, hw] at h
    simp only [entropy_spectral] at h
    exact h

def fixed (Φ : Channel A B) (τ : State A) := sSup (fixedValues Φ τ)

theorem fixed_eq (Φ : Channel A B) (τ : State A) : fixed Φ τ = fixedChi Φ τ :=
  (fixed_max Φ τ).csSup_eq

theorem one_use [Nonempty A] (Φ : Channel A B) :
    IsGreatest (Set.range (fixed Φ)) (chi Φ) := by
  constructor
  · obtain ⟨τ,h⟩ := chi_attained Φ
    exact ⟨τ, (fixed_eq _ _).trans h⟩
  · rintro _ ⟨τ,rfl⟩
    exact (fixed_eq _ _).trans_le (fixed_le_chi _ _)

theorem cor_five_local (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ ∀ x : PureVector A,
      x.amp ∈ LinearMap.range τ.marginalA.matrix.mulVecLin →
        (V.outputChannel.applyState x.state).matrix.rank ≤ 2) :
    fixed (V.outputChannel.prod Ψ) τ ≤
      fixed V.outputChannel τ.marginalA + fixed Ψ τ.marginalB := by
  simp only [fixed_eq]
  exact corollary_five_local V Ψ τ (h.imp_right (upperRank_image_iff V _ _).mpr)

def optimal (Φ : Channel A B) := sSup (Set.range (fixed Φ))

theorem optimal_eq [Nonempty A] (Φ : Channel A B) : optimal Φ = chi Φ :=
  (one_use Φ).csSup_eq

theorem cor_five [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ ∀ x : PureVector A, (Φ.applyState x.state).matrix.rank ≤ 2) :
    optimal (Φ.prod Ψ) = optimal Φ + optimal Ψ ∧
    Channel.classicalCapacity.{0,0,0} Φ * Real.log 2 = optimal Φ ∧
    Channel.classicalCapacity.{0,0,0} (Φ.prod Ψ) * Real.log 2 =
      optimal Φ + Channel.classicalCapacity.{0,0,0} Ψ * Real.log 2 := by
  simp only [optimal_eq]
  exact corollary_five Φ Ψ h

end Definitions

section ExtraConclusions

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- The witness clause of Corollary 2, for any two dilations. -/
theorem cor_two_witness (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (z : PureVector (A × C))
    (h : spectral ((V.outputChannel.prod W.outputChannel).applyState z.state) <
      minOut V.outputChannel + minOut W.outputChannel) :
    let X := LinearMap.range z.state.marginalA.matrix.mulVecLin
    let X' := LinearMap.range z.state.marginalB.matrix.mulVecLin
    Module.finrank ℂ X = Module.finrank ℂ X' ∧
      3 ≤ Module.finrank ℂ X ∧ 3 ≤ upperRank (imageSpace V X) ∧
      3 ≤ upperRank (imageSpace W X') := by
  rw [min_eq, min_eq] at h
  apply necessary_ranks V W z
  unfold Violation
  rw [entropy_spectral]
  exact h

theorem cor_five_all (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ ∀ x : PureVector A, (Φ.applyState x.state).matrix.rank ≤ 2)
    (τ : State (A × C)) :
    fixed (Φ.prod Ψ) τ ≤ fixed Φ τ.marginalA + fixed Ψ τ.marginalB := by
  simp only [fixed_eq]
  exact (eligible_channel Φ h).fixed_le Ψ τ

end ExtraConclusions

end StrongAdditivity.Paper
