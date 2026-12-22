import StrongAdditivity.Conditionals
import StrongAdditivity.ChannelSymmetry
import QIT.States.Purification.Canonical

/-! # Diagonal blocks of a joint input and the untouched register -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Trace out the purifying register while retaining the input and reference. -/
def inputPair (y : PureVector (A × (D × F))) : State (A × D) :=
  (y.state.reindex (Equiv.prodAssoc A D F).symm).marginalA

theorem inputPair_entry (y : PureVector (A × (D × F))) (i j : A) (d e : D) :
    (inputPair y).matrix (i,d) (j,e) = ∑ f, y.amp (i,d,f) * star (y.amp (j,e,f)) := rfl

theorem inputPair_left (y : PureVector (A × (D × F))) :
    (inputPair y).marginalA = y.state.marginalA := by
  ext i j
  rw [State.marginalA_matrix,State.marginalA_matrix]
  simp only [partialTraceB,inputPair_entry,PureVector.state_matrix_apply,Fintype.sum_prod_type]

/-- Canonical purification with the two input systems in front. -/
def inputPurification (τ : State (A × D)) : PureVector (A × (D × (A × D))) :=
  τ.canonicalPurification.reindex
    ((Equiv.prodComm (A × D) (A × D)).trans (Equiv.prodAssoc A D (A × D)))

theorem inputPair_purification (τ : State (A × D)) : inputPair (inputPurification τ) = τ := by
  apply State.ext
  exact τ.canonicalPurification_matrix

theorem purification_left (τ : State (A × D)) :
    (inputPurification τ).state.marginalA = τ.marginalA := by
  rw [← inputPair_left,inputPair_purification]

theorem purification_outcome (τ : State (A × D)) :
    outcome (inputPurification τ) = diagProb τ.marginalA := by
  rw [← diag_eq_outcome,purification_left]

/-- The unnormalized diagonal block on D, in the chosen input basis. -/
def inputBlock (τ : State (A × D)) (i : A) : CMatrix D :=
  τ.matrix.submatrix (fun d => (i,d)) (fun d => (i,d))

def postInput (τ : State (A × D)) (i : A) : State D :=
  (branch (inputPurification τ) i).state.marginalA

theorem block_probability (τ : State (A × D)) (i : A) :
    (inputBlock τ i).trace.re = diagProb τ.marginalA i := rfl

/-- In a branch of positive mass this identifies the normalized diagonal block
uniquely. In a zero branch it proves that the whole block vanishes. -/
theorem postInput_matrix (τ : State (A × D)) (i : A) :
    diagProb τ.marginalA i • (postInput τ i).matrix = inputBlock τ i := by
  let y := inputPurification τ
  have hb := branch_matrix y i
  rw [show outcome y = diagProb τ.marginalA from purification_outcome τ] at hb
  have hτ : inputPair y = τ := inputPair_purification τ
  change diagProb τ.marginalA i • (branch y i).state.marginalA.matrix =
    inputBlock τ i
  have hh : inputBlock τ i = inputBlock (inputPair y) i := congrArg (fun ρ => inputBlock ρ i) hτ.symm
  rw [hh]
  ext d e
  change (diagProb τ.marginalA i) • ((branch y i).state.marginalA.matrix d e) =
    (inputPair y).matrix (i,d) (i,e)
  rw [inputPair_entry,State.marginalA_matrix,partialTraceB,Finset.smul_sum]
  exact Finset.sum_congr rfl fun f _ =>
    congrArg (fun M : CMatrix (D × (A × D)) => M (d,f) (e,f)) hb

def blockMean (τ : State (A × D)) : ℝ :=
  ∑ i, diagProb τ.marginalA i * entropy (postInput τ i)

theorem retained_input (τ : State (A × D)) :
    retained (inputPurification τ) = blockMean τ := by
  rw [retained,purification_outcome]
  rfl

/-- Commuting a partial trace through an arbitrary channel on the other wire. -/
theorem remove_purifier (Φ : Channel A B) (y : PureVector (A × (D × F))) :
    (Φ.prod (reflIso (D × F)).outputChannel).applyState y.state =
      (Φ.prod (Channel.idChannel D)).applyState (inputPair y) := by
  have he : (Φ.prod (reflIso (D × F)).outputChannel).map =
      (Φ.prod (Channel.idChannel D)).map.comp
        ((MatrixMap.partialTraceB (A × D) F).comp (relabelMap (Equiv.prodAssoc A D F).symm)) := by
    apply map_ext_prod
    intro X Y
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    have ht : MatrixMap.partialTraceB (A × D) F
        (relabelMap (Equiv.prodAssoc A D F).symm (X.kronecker Y)) =
          X.kronecker (partialTraceB Y) := by
      ext ⟨a,d⟩ ⟨b,e⟩
      change (∑ f, X a b * Y (d,f) (e,f)) = X a b * ∑ f, Y (d,f) (e,f)
      rw [Finset.mul_sum]
    rw [ht,Channel.prod_map_kronecker,Channel.prod_map_kronecker,
      Channel.idChannel_map_eq_linearMap_id,LinearMap.id_apply]
    have hd : (reflIso (D × F)).outputChannel.map Y = partialTraceB Y := by
      rw [ReferenceIsometry.outputChannel_map]
      simp [reflIso]
    rw [hd]
  exact State.ext (DFunLike.congr_fun he y.state.matrix)

theorem purified_output (V : ReferenceIsometry A (B × E)) (τ : State (A × D)) :
    jointEnt V (inputPurification τ) =
      entropy ((V.outputChannel.prod (Channel.idChannel D)).applyState τ) := by
  change entropy (extended V (inputPurification τ)) = _
  rw [extended_eq,remove_purifier,inputPair_purification]

end StrongAdditivity
