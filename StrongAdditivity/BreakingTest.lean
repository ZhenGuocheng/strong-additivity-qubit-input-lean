import StrongAdditivity.QutritFrames
import QIT.Core.Map.ChoiCharacterization
import QIT.Entanglement.PPT
import QIT.States.MaximallyEntangled

/-! # Negative partial transpose as a test for entanglement breaking -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]

/-- Test the channel on all bipartite inputs with any finite reference. -/
def EntanglementBreaking (Φ : Channel A B) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : State (A × R)),
    QIT.IsSeparable.{0,0,0} ((Φ.prod (Channel.idChannel R)).applyState ρ)

/-- Partial transpose on the input leg of the unnormalized Choi matrix. -/
def pptMatrix (Φ : Channel A B) := partialTransposeA Φ.map.choi

theorem ppt_entry (V : ReferenceIsometry A (B × E)) (i j : A) (b c : B) :
    pptMatrix V.outputChannel (i,b) (j,c) =
      (columns V j * (columns V i)ᴴ) b c := by
  change V.outputChannel.map (Matrix.single j i 1) b c = _
  rw [ReferenceIsometry.outputChannel_map]
  simp [partialTraceB,columns,Matrix.mul_apply,Matrix.single_apply,ite_mul,mul_ite,
    ite_and]

variable [Nonempty A]

/-- The reference comes last. This order puts the input transpose on
the second tensor factor in the separability test. -/
def choiOutput (Φ : Channel A B) : State (B × A) :=
  (Φ.prod (Channel.idChannel A)).applyState (State.maximallyEntangled (Equiv.refl A))

theorem normalized_identity_choi :
    (State.maximallyEntangled (Equiv.refl A)).matrix =
      (Fintype.card A : ℂ)⁻¹ • MatrixMap.choi (LinearMap.id : MatrixMap A A) := by
  rw [MatrixMap.choi_id]
  ext ⟨i,j⟩ ⟨k,l⟩
  have hx : invRoot (Fintype.card A) ^ 2 = (Fintype.card A : ℂ)⁻¹ := invRoot_sq _
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [State.maximallyEntangled,PureVector.maximallyEntangled_amp,h,g,Matrix.vecMulVec_apply]
  simpa [invRoot,sq] using hx

theorem choiOutput_matrix (Φ : Channel A B) :
    (choiOutput Φ).matrix = (Fintype.card A : ℂ)⁻¹ •
      Φ.map.choi.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A) := by
  change MatrixMap.kron Φ.map (Channel.idChannel A).map
    (State.maximallyEntangled (Equiv.refl A)).matrix = _
  rw [Channel.idChannel_map_eq_linearMap_id,normalized_identity_choi,map_smul,
    MatrixMap.kron_id_choi_id]

theorem ppt_of_choi_separable (Φ : Channel A B)
    (h : QIT.IsSeparable.{0,0,0} (choiOutput Φ)) : (pptMatrix Φ).PosSemidef := by
  have hp := isPPT_of_isSeparable h
  rw [IsPPT,choiOutput_matrix] at hp
  have hs := hp.submatrix (Equiv.prodComm A B)
  have he : (((Fintype.card A : ℂ)⁻¹) • pptMatrix Φ).PosSemidef := hs
  have hc : (0 : ℂ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have ht := he.smul hc.le
  rwa [smul_smul,mul_inv_cancel₀ hc.ne',one_smul] at ht

theorem not_breaking_of_npt (Φ : Channel A B) (h : ¬ (pptMatrix Φ).PosSemidef) :
    ¬ QIT.IsSeparable.{0,0,0} (choiOutput Φ) ∧ ¬ EntanglementBreaking Φ := by
  have hn := mt (ppt_of_choi_separable Φ) h
  exact ⟨hn,fun he => hn (he (State.maximallyEntangled (Equiv.refl A)))⟩

end StrongAdditivity
