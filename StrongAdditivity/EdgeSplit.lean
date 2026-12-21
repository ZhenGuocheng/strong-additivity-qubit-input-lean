import StrongAdditivity.Cycle

/-! # From six oriented entries to three weighted skew pairs -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I A B D F : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem liftKet_comp (V : ReferenceIsometry I A) (W : ReferenceIsometry A B) (x : PureVector I) :
    liftKet (W.comp V) x = liftKet W (liftKet V x) := by
  apply ket_ext
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem apply_comp (V : ReferenceIsometry I A) (W : ReferenceIsometry A B)
    (y : PureVector (I × D)) : (W.comp V).applyPureVector y = W.applyPureVector (V.applyPureVector y) := by
  apply ket_ext
  funext p
  exact (congrFun (Matrix.mulVec_mulVec (fun i => y.amp (i,p.2)) W.matrix V.matrix) p.1).symm

omit [DecidableEq A] in
theorem mass_smul (v : A → ℂ) (c : ℂ) : mass (c • v) = Complex.normSq c * mass v := by
  simp only [mass_normSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

namespace EdgeWeights

theorem split_amp (a : EdgeWeights) (x : PureVector Tri) (s : Slot) :
    (liftKet a.splitIso x).amp s = a.factor s * x.amp s.1 := by
  simp [liftKet, splitIso, Matrix.mulVec, dotProduct, ite_mul]

theorem split_slice (a : EdgeWeights) (y : PureVector (Tri × A)) (s : Slot) :
    slice (a.splitIso.applyPureVector y) s = a.factor s • slice y s.1 := by
  funext j
  simp [slice, ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    splitIso, Matrix.mulVec, dotProduct, ite_mul]

theorem split_outcome (a : EdgeWeights) (y : PureVector (Tri × A)) (s : Slot) :
    outcome (a.splitIso.applyPureVector y) s = (a.w s) ^ 2 * outcome y s.1 := by
  change mass (slice (a.splitIso.applyPureVector y) s) = _
  rw [split_slice, mass_smul, normSq_factor]
  rfl

theorem split_signed (a : EdgeWeights) (y : PureVector (Tri × A)) :
    liftKet a.splitIso (rootKet (outcome y)) =
      signedRoot (outcome (a.splitIso.applyPureVector y)) := by
  apply ket_ext
  funext s
  rw [split_amp, signedRoot_amp, split_outcome, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (a.nonneg s), Complex.ofReal_mul, factor, mul_assoc]
  rfl

theorem split_term (a : EdgeWeights) (y : PureVector (Tri × (D × F))) (s : Slot) :
    outcome (a.splitIso.applyPureVector y) s * ent (branch (a.splitIso.applyPureVector y) s) =
      a.w s ^ 2 * (outcome y s.1 * ent (branch y s.1)) := by
  have he := G_branch (a.splitIso.applyPureVector y) s
  rw [split_slice, show coeff (a.factor s • slice y s.1) = a.factor s • coeff (slice y s.1)
      from rfl, G_smul, G_branch, split_outcome, normSq_factor, phi_mul] at he
  have hw := block_weight y s.1
  change (hsInner (coeff (slice y s.1)) (coeff (slice y s.1))).re = outcome y s.1 at hw
  rw [hw] at he
  rw [split_outcome]
  linarith

theorem split_retained (a : EdgeWeights) (y : PureVector (Tri × (D × F))) :
    retained (a.splitIso.applyPureVector y) = retained y := by
  change ∑ s : Tri × Bool, outcome (a.splitIso.applyPureVector y) s *
    ent (branch (a.splitIso.applyPureVector y) s) = _
  rw [Fintype.sum_prod_type, retained]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [split_term]
  rw [← Finset.sum_mul, a.norm, one_mul]
  rfl

theorem split_signal (a : EdgeWeights) (y : PureVector (Tri × A)) :
    signal sixIso.outputChannel (signedRoot (outcome (a.splitIso.applyPureVector y))) =
      signal a.frame.outputChannel (rootKet (outcome y)) := by
  simp only [signal, output_eq_left, ← liftKet_state, ← split_signed, frame, liftKet_comp]

theorem split_joint (a : EdgeWeights) (y : PureVector (Tri × (D × F))) :
    jointEnt sixIso (a.splitIso.applyPureVector y) = jointEnt a.frame y := by
  rw [jointEnt, frame, jointEnt, apply_comp]

end EdgeWeights

def SixBound (y : PureVector (Slot × (D × F))) : Prop :=
  signal sixIso.outputChannel (signedRoot (outcome y)) + retained y ≤ jointEnt sixIso y

theorem filtered_of_six (a : EdgeWeights) (y : PureVector (Tri × (D × F)))
    (h : SixBound (a.splitIso.applyPureVector y)) : FilteredBound a.frame y := by
  rwa [SixBound, EdgeWeights.split_signal, EdgeWeights.split_retained, EdgeWeights.split_joint] at h

theorem strong_scaled_of_six (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∀ y : PureVector (Slot × (D × F)), SixBound y)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω :=
  strong_on_edges (EdgeWeights.scaled d hd).frame_edge (fun y => filtered_of_six _ y (hs _)) ω h

end StrongAdditivity
