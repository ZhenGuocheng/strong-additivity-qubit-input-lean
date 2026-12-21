import StrongAdditivity.SkewTransfer

/-! # The three analytic inputs after classifying the support -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT RankSpace

def OneSmallPure : Prop :=
  ∀ {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (z : PureVector ((B × E) × (D × F))),
    Fintype.card B ≤ 2 ∨ Fintype.card E ≤ 2 → PureBound z

def CrossPure : Prop :=
  ∀ {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (z : PureVector ((B × E) × (D × F))),
    Cross (supportMatrix (supp z.state.marginalA)) → PureBound z

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem factor_of_range (M : Matrix B E ℂ) (U : Matrix B A ℂ)
    (h : M.mulVecLin.range ≤ U.mulVecLin.range) : ∃ W : Matrix A E ℂ, U * W = M := by
  choose v hv using fun j => show ∃ w, U *ᵥ w = M.col j from
    h (show M.col j ∈ M.mulVecLin.range from ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩)
  refine ⟨Matrix.of fun a j => v j a, ?_⟩
  ext i j
  exact congrFun (hv j) i

theorem imageSpace_of_factor (U : ReferenceIsometry A B) (V : ReferenceIsometry C E)
    {z : B × E → ℂ} (W : Matrix A C ℂ) (h : U.matrix * W * V.matrixᵀ = coeff z) :
    z ∈ imageSpace (U.prod V) ⊤ := by
  let x := fun p : A × C => W p.1 p.2
  refine ⟨x,Submodule.mem_top, ?_⟩
  apply coeff_injective
  rw [Matrix.mulVecLin_apply, coeff_local]
  exact h

theorem pure_small_left (h₂ : OneSmallPure) (z : PureVector ((B × E) × (D × F)))
    (hs : SmallRange (supportMatrix (supp z.state.marginalA))) : PureBound z := by
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨U,hU⟩ := subspace_frame S
  apply pure_of_local U (reflIso E) ⊤ z
  · intro v hv
    obtain ⟨W,hW⟩ := factor_of_range (coeff v) U.matrix ((he ⟨v,hv⟩).trans hU.ge)
    apply imageSpace_of_factor _ _ W
    rw [hW, reflIso, Matrix.transpose_one, Matrix.mul_one]
  · exact fun y _ => h₂ y (Or.inl ((Fintype.card_fin _).trans_le hS))

theorem pure_small_right (h₂ : OneSmallPure) (z : PureVector ((B × E) × (D × F)))
    (hs : SmallRange (fun w => (supportMatrix (supp z.state.marginalA) w)ᵀ)) :
    PureBound z := by
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨V,hV⟩ := subspace_frame S
  apply pure_of_local (reflIso B) V ⊤ z
  · intro v hv
    obtain ⟨W,hW⟩ := factor_of_range (coeff v)ᵀ V.matrix ((he ⟨v,hv⟩).trans hV.ge)
    apply imageSpace_of_factor _ _ Wᵀ
    rw [reflIso, Matrix.one_mul, ← Matrix.transpose_mul, hW, Matrix.transpose_transpose]
  · exact fun y _ => h₂ y (Or.inr ((Fintype.card_fin _).trans_le hS))

theorem upper_two_of_cases (h₂ : OneSmallPure) (hc : CrossPure) (h₆ : SixBlockEstimate) :
    UpperTwoPure := by
  intro B E D F _ _ _ _ _ _ _ _ z h
  rcases local_classification _ h with h₁ | hl | hr | hs | ha
  · exact (strong_pure_iff z).mp (strong_upper_one _ h₁)
  · exact pure_small_left h₂ z hl
  · exact pure_small_right h₂ z hr
  · exact hc z hs
  · exact pure_scaled h₆ z ha

end StrongAdditivity
