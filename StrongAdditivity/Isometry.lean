import StrongAdditivity.Formation
import QIT.Channels.Stinespring
import QIT.Channels.Topology

/-!
# Isometric images of ensembles

For a finite Stinespring isometry, the support of the joint output equals
the isometric image of the input support. This is an equality even when
the input is singular. Positive-weight decompositions pull back exactly.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B E I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype I]

theorem Law.mix_channel (w : Law I) (x : I → State A) (Φ : Channel A B) :
    Φ.applyState (w.mix x) = w.mix fun i => Φ.applyState (x i) := by
  apply State.ext
  change Φ.map (w.mix x).matrix = _
  rw [Law.mix_matrix, Law.mix_matrix, map_sum]
  exact Finset.sum_congr rfl (fun i _ => (Φ.map.restrictScalars ℝ).map_smul (w i) (x i).matrix)

/-- Joint output including the environment, before partial trace. -/
def liftState (V : ReferenceIsometry A B) (ρ : State A) : State B :=
  (Channel.ofReferenceIsometry V).applyState ρ

theorem lift_matrix (V : ReferenceIsometry A B) (ρ : State A) :
    (liftState V ρ).matrix = V.matrix * ρ.matrix * V.matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply V _

theorem compress_lift (V : ReferenceIsometry A B) (ρ : State A) :
    V.matrixᴴ * (liftState V ρ).matrix * V.matrix = ρ.matrix := by
  rw [lift_matrix, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, V.isometry,
    Matrix.mul_one, ← Matrix.mul_assoc, V.isometry, Matrix.one_mul]

theorem lift_injective (V : ReferenceIsometry A B) : Function.Injective (liftState V) := by
  intro ρ σ h
  apply State.ext
  rw [← compress_lift V ρ, h, compress_lift]

theorem lift_mix (V : ReferenceIsometry A B) (w : Law I) (x : I → State A) :
    liftState V (w.mix x) = w.mix fun i => liftState V (x i) :=
  w.mix_channel x (Channel.ofReferenceIsometry V)

theorem output_eq_left (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    V.outputChannel.applyState ρ = (liftState V ρ).marginalA :=
  V.outputChannel_applyState ρ

def liftKet (V : ReferenceIsometry A B) (x : PureVector A) : PureVector B where
  amp := V.matrix *ᵥ x.amp
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose, V.trace_apply_block,
      x.trace_rankOne_eq_one]

@[simp] theorem liftKet_state (V : ReferenceIsometry A B) (x : PureVector A) :
    (liftKet V x).state = liftState V x.state := by
  apply State.ext
  rw [lift_matrix]
  exact rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose _ _

/-- The actual subspace `VX` in the manuscript. -/
def imageSpace (V : ReferenceIsometry A B) (X : Submodule ℂ (A → ℂ)) :
    Submodule ℂ (B → ℂ) := X.map V.matrix.mulVecLin

theorem mem_imageSpace (V : ReferenceIsometry A B) (X : Submodule ℂ (A → ℂ)) (y : B → ℂ) :
    y ∈ imageSpace V X ↔ ∃ x ∈ X, V.matrix *ᵥ x = y := Iff.rfl

theorem supp_lift (V : ReferenceIsometry A B) (ρ : State A) :
    supp (liftState V ρ) = imageSpace V (supp ρ) := by
  ext y
  rw [mem_imageSpace]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨ρ.matrix *ᵥ V.matrixᴴ *ᵥ u, ⟨V.matrixᴴ *ᵥ u, rfl⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, lift_matrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨V.matrix *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, lift_matrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      V.isometry, Matrix.mul_one]

theorem rank_lift (V : ReferenceIsometry A B) (ρ : State A) :
    (liftState V ρ).matrix.rank = ρ.matrix.rank := by
  apply le_antisymm
  · rw [lift_matrix]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← compress_lift V ρ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem pullback_ket (V : ReferenceIsometry A B) (X : Submodule ℂ (A → ℂ))
    (y : PureVector B) (h : y.amp ∈ imageSpace V X) :
    ∃ x : PureVector A, x.amp ∈ X ∧ liftKet V x = y := by
  obtain ⟨v, hv, he⟩ := (mem_imageSpace V X y.amp).mp h
  have hn : (rankOneMatrix v).trace = 1 := by
    have ht := y.trace_rankOne_eq_one
    rwa [← he, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose,
      V.trace_apply_block] at ht
  refine ⟨⟨v, hn⟩, hv, ?_⟩
  cases y
  simp only [PureVector.mk.injEq, liftKet]
  exact he

theorem pullback_ensemble (V : ReferenceIsometry A B) (ρ : State A) (w : Law I)
    (y : I → PureVector B) (hw : ∀ i, 0 < w i)
    (he : w.mix (fun i => (y i).state) = liftState V ρ) :
    ∃ x : I → PureVector A, w.mix (fun i => (x i).state) = ρ ∧
      (∀ i, (x i).amp ∈ supp ρ) ∧ ∀ i, liftKet V (x i) = y i := by
  have hm (i : I) : (y i).amp ∈ imageSpace V (supp ρ) := by
    rw [← supp_lift, ← he]
    exact w.ket_mem_mix y (hw i)
  choose x hx heq using fun i => pullback_ket V _ (y i) (hm i)
  refine ⟨x, lift_injective V ?_, hx, heq⟩
  rw [lift_mix, ← he]
  simp_rw [← liftKet_state, heq]

end StrongAdditivity
