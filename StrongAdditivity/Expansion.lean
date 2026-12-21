import StrongAdditivity.Isometry
import StrongAdditivity.Branches

/-!
# Expansion in an orthonormal basis of the left support

The nonzero eigenvalues of the left marginal are used only to exhibit an
isometry with the required number of columns. The expansion itself works for
any isometry whose range contains the support.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem Law.supp_mix_le (w : Law I) (x : I → State A) (K : Submodule ℂ (A → ℂ))
    (h : ∀ i, 0 < w i → supp (x i) ≤ K) : supp (w.mix x) ≤ K := by
  rintro _ ⟨u, rfl⟩
  rw [Matrix.mulVecLin_apply, w.mix_matrix, Matrix.sum_mulVec]
  apply K.sum_mem
  intro i _
  rw [Matrix.smul_mulVec]
  rcases (w.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_smul]
    exact K.zero_mem
  · exact (K.restrictScalars ℝ).smul_mem (w i) (h i hi ⟨u, rfl⟩)

theorem coeff_range (z : PureVector (A × B)) :
    supp z.state.marginalA = (coeff z.amp).mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · unfold supp
    rw [pure_left, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact (rank_left z).ge

theorem col_mem_supp (z : PureVector (A × B)) (b : B) :
    (fun a => z.amp (a, b)) ∈ supp z.state.marginalA := by
  rw [coeff_range]
  exact ⟨Pi.single b 1, Matrix.mulVec_single_one _ _⟩

theorem apply_left (V : ReferenceIsometry I A) (z : PureVector (I × B)) :
    (V.applyPureVector z).state.marginalA = liftState V z.state.marginalA :=
  State.ext ((V.marginalA_applyPureVector z).trans (lift_matrix V z.state.marginalA).symm)

theorem apply_right (V : ReferenceIsometry I A) (z : PureVector (I × B)) :
    (V.applyPureVector z).state.marginalB = z.state.marginalB := by
  apply State.ext
  rw [State.marginalB_matrix, PureVector.state_matrix, V.applyPureVector_amp,
    V.rankOne_applyAmp, V.partialTraceA_applyMatrix]
  rfl

/-- Coefficients in any orthonormal frame containing the support. -/
theorem expand_in (V : ReferenceIsometry I A) (z : PureVector (A × B))
    (h : supp z.state.marginalA ≤ V.matrix.mulVecLin.range) :
    ∃ y : PureVector (I × B), V.applyPureVector y = z := by
  let u : I × B → ℂ := fun ij => (V.matrixᴴ *ᵥ fun a => z.amp (a, ij.2)) ij.1
  have hu : V.applyAmp u = z.amp := by
    funext p
    have hp := (V.imageProjector_mulVec_eq_self_iff (fun a => z.amp (a, p.2))).mpr
      (h (col_mem_supp z p.2))
    rw [ReferenceIsometry.imageProjector, ← Matrix.mulVec_mulVec] at hp
    exact congrFun hp p.1
  have hn : (rankOneMatrix u).trace = 1 := by
    rw [← V.trace_applyMatrix (rankOneMatrix u), ← V.rankOne_applyAmp, hu,
      z.trace_rankOne_eq_one]
  refine ⟨⟨u, hn⟩, ?_⟩
  cases z
  simp only [ReferenceIsometry.applyPureVector, PureVector.mk.injEq]
  exact hu

/-- Restrict a unitary to an injectively selected set of columns. -/
def selectColumns (U : Matrix.unitaryGroup A ℂ) (e : I ↪ A) : ReferenceIsometry I A where
  matrix := (U : CMatrix A).submatrix id e
  isometry := by
    ext i j
    have h := congrArg (fun M : CMatrix A => M (e i) (e j)) (Unitary.coe_star_mul_self U)
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] using h

/-- Exact rank-sized frame. No zero eigenvectors are included. -/
theorem support_frame (ρ : State A) (hc : Fintype.card I = ρ.matrix.rank) :
    ∃ V : ReferenceIsometry I A, supp ρ ≤ V.matrix.mulVecLin.range := by
  classical
  let h := ρ.pos.isHermitian
  let U := h.eigenvectorUnitary
  let e : I ≃ {i : A // h.eigenvalues i ≠ 0} :=
    Fintype.equivOfCardEq (hc.trans h.rank_eq_card_non_zero_eigs)
  let V := selectColumns U (e.toEmbedding.trans (Function.Embedding.subtype _))
  refine ⟨V, ?_⟩
  have ht : supp ((spectrumLaw ρ).mix (fun j => (eigenket ρ j).state)) ≤
      V.matrix.mulVecLin.range := by
    apply Law.supp_mix_le
    intro j hj
    apply supp_pure_le
    let k : {i : A // h.eigenvalues i ≠ 0} := ⟨j, hj.ne'⟩
    refine ⟨Pi.single (e.symm k) 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    funext a
    change (U : CMatrix A) a (e (e.symm k)).val = (U : CMatrix A) a k.val
    rw [e.apply_symm_apply]
  rwa [spectral_mix] at ht

theorem rank_expansion (z : PureVector (A × B)) (hc : Fintype.card I = z.state.marginalA.matrix.rank) :
    ∃ (V : ReferenceIsometry I A) (y : PureVector (I × B)), V.applyPureVector y = z := by
  obtain ⟨V, hv⟩ := support_frame _ hc
  obtain ⟨y, hy⟩ := expand_in V z hv
  exact ⟨V, y, hy⟩

theorem positive_outcome_of_full_rank (z : PureVector (I × B))
    (hr : z.state.marginalA.matrix.rank = Fintype.card I) (i : I) : 0 < outcome z i := by
  by_contra! h
  have hs := (mass_zero_iff (slice z i)).mp ((outcome z).nonneg i |>.antisymm' h)
  have hc : (coeff z.amp)ᵀ *ᵥ Pi.single i 1 = 0 := by
    rw [Matrix.mulVec_single_one]
    exact hs
  have hk : (coeff z.amp)ᵀ.mulVecLin.ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have hdim := (coeff z.amp)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hdim
    change (coeff z.amp)ᵀ.rank + _ = Fintype.card I at hdim
    have he : (coeff z.amp)ᵀ.rank = Fintype.card I := by
      rw [Matrix.rank_transpose]
      exact (rank_left z).symm.trans hr
    rw [he] at hdim
    exact Nat.add_left_cancel (hdim.trans (Nat.add_zero _).symm)
  have he : Pi.single i (1 : ℂ) ∈ (coeff z.amp)ᵀ.mulVecLin.ker := hc
  rw [hk, Submodule.mem_bot] at he
  simpa using congrFun he i

end StrongAdditivity
