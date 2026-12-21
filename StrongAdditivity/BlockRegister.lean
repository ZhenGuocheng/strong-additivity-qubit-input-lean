import StrongAdditivity.SixJensen
import StrongAdditivity.Conditionals

/-! # Adding local registers to the coefficient matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I A B C E D F : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Apply the array on the first register and retain the two local labels. -/
def register (T : ReferenceIsometry I (A × C)) (B E : Type)
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] :
    ReferenceIsometry (I × (B × E)) ((A × B) × (C × E)) :=
  parallel T (reflIso (B × E))

theorem register_entry (T : ReferenceIsometry I (A × C)) (a : A) (b : B) (c : C) (e : E)
    (i : I) (k : B × E) :
    (register T B E).matrix ((a,b),(c,e)) (i,k) =
      T.matrix (a,c) i * (1 : CMatrix (B × E)) (b,e) k := rfl

theorem register_apply (T : ReferenceIsometry I (A × C)) (v : I × (B × E) → ℂ)
    (a : A) (b : B) (c : C) (e : E) :
    ((register T B E).matrix *ᵥ v) ((a,b),(c,e)) =
      ∑ i, T.matrix (a,c) i * v (i,b,e) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, register_entry, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Prod.mk.injEq, ite_and]
  simp

def withRegisters (z : PureVector ((I × (B × E)) × (D × F))) :
    PureVector (I × ((B × D) × (E × F))) :=
  z.reindex ((Equiv.prodAssoc I (B × E) (D × F)).trans
    ((Equiv.refl I).prodCongr (Equiv.prodProdProdComm B E D F)))

abbrev separate (z : PureVector ((I × (B × E)) × (D × F))) :=
  z.reindex (Equiv.prodAssoc I (B × E) (D × F))

theorem withRegisters_right (z : PureVector ((I × (B × E)) × (D × F))) :
    (withRegisters z).state.marginalB = groupPairs (separate z).state.marginalB := by
  apply State.ext
  ext i j
  simp [withRegisters, separate, groupPairs, PureVector.reindex_state, State.marginalB_matrix,
    partialTraceA]

theorem separate_right (z : PureVector ((I × (B × E)) × (D × F))) :
    (separate z).state.marginalB.marginalB = z.state.marginalB := by
  rw [separate, PureVector.reindex_state]
  exact discard_right _

theorem register_retained (z : PureVector ((I × (B × E)) × (D × F))) :
    EF z.state.marginalB ≤ retained (withRegisters z) := by
  have h := EF_le_retained (withRegisters z)
  rw [withRegisters_right] at h
  rw [← separate_right]
  exact (EF_marginalB_le _).trans h

theorem register_prob (z : PureVector ((I × (B × E)) × (D × F))) :
    outcome (withRegisters z) = diagProb z.state.marginalA.marginalA := by
  rw [← diag_eq_outcome]
  congr 1
  apply State.ext
  ext i j
  simp [withRegisters, PureVector.reindex_state, State.marginalA_matrix, partialTraceB,
    Equiv.prodAssoc, Equiv.prodProdProdComm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro _ _
  exact Finset.sum_comm

theorem register_group (T : ReferenceIsometry I (A × C))
    (z : PureVector ((I × (B × E)) × (D × F))) :
    (((register T B E).applyPureVector z).reindex
      (Equiv.prodProdProdComm (A × B) (C × E) D F)).reindex
      ((Equiv.prodAssoc A B D).prodCongr (Equiv.prodAssoc C E F)) =
      (T.applyPureVector (withRegisters z)).reindex (Equiv.prodProdProdComm A C (B × D) (E × F)) := by
  apply ket_ext
  funext x
  rcases x with ⟨⟨a,b,d⟩,c,e,f⟩
  change ((register T B E).matrix *ᵥ (fun i => z.amp (i,d,f))) ((a,b),(c,e)) = _
  rw [register_apply]
  rfl

theorem register_joint (T : ReferenceIsometry I (A × C))
    (z : PureVector ((I × (B × E)) × (D × F))) :
    entropy (groupPairs ((register T B E).applyPureVector z).state).marginalA =
      jointEnt T (withRegisters z) := by
  have hh := congrArg (fun x => entropy x.state.marginalA) (register_group T z)
  rw [PureVector.reindex_state, State.marginalA_reindex_prodCongr, entropy_reindex,
    PureVector.reindex_state, PureVector.reindex_state] at hh
  exact hh

end StrongAdditivity
