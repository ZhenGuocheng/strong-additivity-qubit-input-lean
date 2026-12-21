import StrongAdditivity.Padding
import StrongAdditivity.RankOne

/-! # Local isometric invariance for the two roofs and the pure-state bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

variable (U : ReferenceIsometry A B) (V : ReferenceIsometry C E)

theorem coeff_local (v : A × C → ℂ) :
    coeff ((U.prod V).matrix *ᵥ v) = U.matrix * coeff v * V.matrixᵀ := by
  ext i j
  change ((U.matrix.kronecker V.matrix) *ᵥ v) (i,j) = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.kronecker, Matrix.mul_apply, Matrix.transpose_apply, coeff, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem coeff_injective {I J : Type} : Function.Injective (@coeff I J) := by
  intro v w h
  funext a
  exact congrArg (fun X => X a.1 a.2) h

theorem ent_local (x : PureVector (A × C)) : ent (liftKet (U.prod V) x) = ent x := by
  apply neg_injective
  rw [← G_unit, ← G_unit]
  change G (coeff ((U.prod V).matrix *ᵥ x.amp)) = _
  rw [coeff_local, G_right, G_left _ _ U.isometry]
  change V.matrixᵀ * V.matrixᴴᵀ = 1
  rw [← Matrix.transpose_mul, V.isometry, Matrix.transpose_one]

theorem EF_local (ρ : State (A × C)) : EF (liftState (U.prod V) ρ) = EF ρ := by
  apply le_antisymm
  · obtain ⟨I,hi,w,x,_,hx,he⟩ := EF_attained ρ
    have hb := EF_le_mean w (fun i => liftKet (U.prod V) (x i))
    simp only [liftKet_state, ← lift_mix, hx] at hb
    rw [← he]
    refine hb.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← liftKet_state]
    exact congrArg (fun a => w i * a) (ent_local U V (x i))
  · obtain ⟨I,hi,w,y,hw,hy,he⟩ := EF_attained (liftState (U.prod V) ρ)
    classical
    obtain ⟨x,hx,_,hk⟩ := pullback_ensemble (U.prod V) ρ w y hw hy
    have hb := EF_le_mean w x
    rw [hx] at hb
    rw [← he]
    refine hb.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hk i]
    exact congrArg (fun a => w i * a) (ent_local U V (x i)).symm

theorem group_local (z : PureVector ((A × C) × (D × F))) :
    ((U.prod V).applyPureVector z).reindex (Equiv.prodProdProdComm B E D F) =
      liftKet ((U.prod (reflIso D)).prod (V.prod (reflIso F)))
        (z.reindex (Equiv.prodProdProdComm A C D F)) := by
  apply ket_ext
  funext p
  rcases p with ⟨⟨b,d⟩,e,f⟩
  simp [PureVector.reindex_amp, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyAmp, liftKet, Matrix.mulVec, dotProduct, ReferenceIsometry.prod,
    Equiv.prodProdProdComm, reflIso, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_ite]

theorem pureBound_local (z : PureVector ((A × C) × (D × F))) :
    PureBound ((U.prod V).applyPureVector z) ↔ PureBound z := by
  rw [PureBound, PureBound, apply_left, apply_right, EF_local,
    groupPairs, groupPairs, ← PureVector.reindex_state, ← PureVector.reindex_state, group_local]
  exact iff_of_eq (congrArg (fun a => EF z.state.marginalA + EF z.state.marginalB ≤ a)
    (ent_local _ _ _))

end StrongAdditivity
