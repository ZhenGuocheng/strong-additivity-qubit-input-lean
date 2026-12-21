import StrongAdditivity.StateSlice
import StrongAdditivity.HermitianPlane

/-! # Pure ensembles with prescribed expectations

For at most three real linear conditions including the trace, every extreme
point has rank one. Compactness removes the closure from Krein–Milman. This
gives a finite ensemble with every weight positive and every component
satisfying all conditions separately.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.Elementwise

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

def DetectsTrace (L : CMatrix A →ₗ[ℝ] (I → ℝ)) :=
  ∀ H : CMatrix A, H.IsHermitian → L H = 0 → H.trace = 0

theorem extreme_rank_one {L : CMatrix A →ₗ[ℝ] (I → ℝ)} (hL : DetectsTrace L)
    (hI : Fintype.card I ≤ 3) (ρ : State A) {X : CMatrix A}
    (he : X ∈ extremePoints ℝ (stateSlice L ρ)) : X.rank ≤ 1 := by
  by_contra! h
  let σ : State A := ⟨X, he.1.1, he.1.2.1⟩
  obtain ⟨V, hv⟩ := subframe (I := Fin 2) σ (by rw [Fintype.card_fin]; exact h)
  obtain ⟨H, hh, hn, hz⟩ := nonzero_direction L hI V
  obtain ⟨t, ht, hp, hm⟩ := perturb_supported σ V hv H hh
  have hk : (pushMatrix V H).IsHermitian := by
    change (V.matrix * H * V.matrixᴴ).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]
  exact not_extreme_of_perturbation L ρ he.1 hn (hL _ hk hz) hz ht hp hm he

theorem fixed_statistics {L : CMatrix A →ₗ[ℝ] (I → ℝ)} (hL : DetectsTrace L)
    (hI : Fintype.card I ≤ 3) (ρ : State A) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (x : J → PureVector A),
      (∀ j, 0 < w j) ∧ w.mix (fun j => (x j).state) = ρ ∧
      ∀ j, L (x j).state.matrix = L ρ.matrix := by
  let S := {x : PureVector A | L x.state.matrix = L ρ.matrix}
  let p : S → CMatrix A := fun x => x.val.state.matrix
  have hc : Continuous fun x : PureVector A => x.state.matrix :=
    State.continuous_matrix.comp PureVector.state_continuous
  have hs : IsClosed S := isClosed_eq (L.continuous_of_finiteDimensional.comp hc) continuous_const
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (isCompact_univ.of_isClosed_subset hs (subset_univ _))
  let : LocallyConvexSpace ℝ (CMatrix A) :=
    inferInstanceAs (LocallyConvexSpace ℝ (A → A → ℂ))
  have hcl : IsClosed (convexHull ℝ (range p)) :=
    (isCompact_hull (p := p) (hc.comp continuous_subtype_val)).isClosed
  have hsub : extremePoints ℝ (stateSlice L ρ) ⊆ range p := by
    intro X he
    let σ : State A := ⟨X, he.1.1, he.1.2.1⟩
    obtain ⟨x, hx⟩ := pure_of_rank_le_one σ (extreme_rank_one hL hI ρ he)
    exact ⟨⟨x, by change L x.state.matrix = _; rw [← hx]; exact he.1.2.2⟩,
      congrArg State.matrix hx.symm⟩
  have hh : stateSlice L ρ ⊆ convexHull ℝ (range p) := by
    rw [← closure_convexHull_extremePoints (slice_compact L ρ) (slice_convex L ρ)]
    exact closure_minimal (convexHull_mono hsub) hcl
  obtain ⟨J, inst, w, x, hw, _, hx⟩ := exists_sum_of_mem_hull (hh (self_mem_slice L ρ))
  exact ⟨J, inst, w, fun j => (x j).val, hw, State.ext hx, fun j => (x j).property⟩

def realDiagonal (A : Type) : CMatrix A →ₗ[ℝ] (A → ℝ) where
  toFun M i := (M i i).re
  map_add' _ _ := rfl
  map_smul' _ _ := by ext i; simp

omit [DecidableEq A] in
theorem realDiagonal_trace : DetectsTrace (realDiagonal A) := by
  intro H hh hz
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : star (H i i) = H i i := hh.apply i i
  have hr : (H i i).re = 0 := congrFun hz i
  change H i i = 0
  exact (Complex.conj_eq_iff_re.mp h).symm.trans (by rw [hr, Complex.ofReal_zero])

/-- In particular, every qutrit state is a finite mixture of pure states
having exactly its diagonal. -/
theorem fixed_diagonal (ρ : State A) (hA : Fintype.card A ≤ 3) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (x : J → PureVector A),
      (∀ j, 0 < w j) ∧ w.mix (fun j => (x j).state) = ρ ∧
      ∀ j, diagProb (x j).state = diagProb ρ := by
  obtain ⟨J, inst, w, x, hw, hx, hd⟩ := fixed_statistics realDiagonal_trace hA ρ
  exact ⟨J, inst, w, x, hw, hx, fun j => Subtype.ext (hd j)⟩

end StrongAdditivity
