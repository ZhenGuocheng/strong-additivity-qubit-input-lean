import StrongAdditivity.Inputs
import StrongAdditivity.Strong

/-!
# Tensor products of Stinespring dilations

Identities are first established on matrix units and then extended by linearity.
Consequently they apply to arbitrary, possibly entangled, joint inputs.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem channel_ext {Φ Ψ : Channel A B} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

theorem map_ext_prod {P Q : MatrixMap (A × C) B}
    (h : ∀ X : CMatrix A, ∀ Y : CMatrix C, P (X.kronecker Y) = Q (X.kronecker Y)) : P = Q := by
  apply LinearMap.ext
  intro M
  rw [MatrixMap.map_eq_sum_single P M, MatrixMap.map_eq_sum_single Q M]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨a, c⟩ := i
  obtain ⟨b, d⟩ := j
  rw [single_prod_eq_kronecker_single, h]

theorem lift_kron (V : ReferenceIsometry A B) (W : ReferenceIsometry C D)
    (X : CMatrix A) (Y : CMatrix C) :
    MatrixMap.ofReferenceIsometry (V.prod W) (X.kronecker Y) =
      (V.matrix * X * V.matrixᴴ).kronecker (W.matrix * Y * W.matrixᴴ) := by
  let M := V.matrix
  let N := W.matrix
  rw [MatrixMap.ofReferenceIsometry_apply]
  change M.kronecker N * X.kronecker Y * (M.kronecker N)ᴴ = _
  rw [show (M.kronecker N)ᴴ = Mᴴ.kronecker Nᴴ from Matrix.conjTranspose_kronecker M N,
    show M.kronecker N * X.kronecker Y = (M * X).kronecker (N * Y) from
      (Matrix.mul_kronecker_mul M X N Y).symm]
  exact (Matrix.mul_kronecker_mul (M * X) Mᴴ (N * Y) Nᴴ).symm

theorem iso_prod (V : ReferenceIsometry A B) (W : ReferenceIsometry C D) :
    Channel.ofReferenceIsometry (V.prod W) =
    (Channel.ofReferenceIsometry V).prod (Channel.ofReferenceIsometry W) := by
  apply channel_ext
  apply map_ext_prod
  intro X Y
  rw [Channel.prod_map_kronecker]
  rw [Channel.ofReferenceIsometry_map, lift_kron, Channel.ofReferenceIsometry_map,
    Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply,
    MatrixMap.ofReferenceIsometry_apply]

theorem lift_left (V : ReferenceIsometry A B) (W : ReferenceIsometry C D) (τ : State (A × C)) :
    (liftState (V.prod W) τ).marginalA = liftState V τ.marginalA := by
  unfold liftState
  rw [iso_prod, State.marginalA_applyState_prod]

theorem lift_right (V : ReferenceIsometry A B) (W : ReferenceIsometry C D) (τ : State (A × C)) :
    (liftState (V.prod W) τ).marginalB = liftState W τ.marginalB := by
  unfold liftState
  rw [iso_prod, State.marginalB_applyState_prod]

/-- Isometry with outputs ordered as `(B × D) × (E × F)`. -/
def parallel (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) :=
  (V.prod W).reindexOutput (Equiv.prodProdProdComm B E D F)

theorem lift_parallel (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) :
    liftState (parallel V W) τ = groupPairs (liftState (V.prod W) τ) :=
  State.ext ((V.prod W).reindexOutput_map (Equiv.prodProdProdComm B E D F) τ.matrix)

theorem output_parallel (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) :
    (parallel V W).outputChannel = V.outputChannel.prod W.outputChannel := by
  apply channel_ext
  apply map_ext_prod
  intro X Y
  rw [Channel.prod_map_kronecker, V.outputChannel_map, W.outputChannel_map]
  change partialTraceB (MatrixMap.ofReferenceIsometry (parallel V W) (X.kronecker Y)) = _
  rw [parallel, ReferenceIsometry.reindexOutput_map, lift_kron]
  ext i j
  simp [partialTraceB, Equiv.prodProdProdComm, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem output_joint (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) :
    (V.outputChannel.prod W.outputChannel).applyState τ =
      (groupPairs (liftState (V.prod W) τ)).marginalA := by
  rw [← output_parallel, output_eq_left, lift_parallel]

theorem msw_parallel (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) :
    outputRoof (V.outputChannel.prod W.outputChannel) τ =
      EF (groupPairs (liftState (V.prod W) τ)) := by
  rw [← output_parallel, msw_roof, lift_parallel]

/-- The convex-roof inequality for the channels, with no loss in dimension. -/
theorem outputRoof_strong (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) (h : StrongBound (liftState (V.prod W) τ)) :
    outputRoof V.outputChannel τ.marginalA + outputRoof W.outputChannel τ.marginalB ≤
      outputRoof (V.outputChannel.prod W.outputChannel) τ := by
  rw [msw_parallel, msw_roof, msw_roof]
  rwa [StrongBound, lift_left, lift_right] at h

theorem output_lower (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) (h : StrongBound (liftState (V.prod W) τ)) :
    Smin V.outputChannel + Smin W.outputChannel ≤
      entropy ((V.outputChannel.prod W.outputChannel).applyState τ) :=
  (add_le_add (Smin_le_roof _ _) (Smin_le_roof _ _)).trans
    ((outputRoof_strong V W τ h).trans (outputRoof_le _ _))

/-- Fixed-average inequality, keeping the mutual information of the outputs. -/
theorem fixedChi_strong (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (τ : State (A × C)) (h : StrongBound (liftState (V.prod W) τ)) :
    fixedChi (V.outputChannel.prod W.outputChannel) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi W.outputChannel τ.marginalB -
        mutualNats ((V.outputChannel.prod W.outputChannel).applyState τ) := by
  have hh := outputRoof_strong V W τ h
  unfold fixedChi mutualNats
  rw [State.marginalA_applyState_prod, State.marginalB_applyState_prod]
  linarith

end StrongAdditivity
