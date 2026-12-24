import StrongAdditivity.CostMixture
import StrongAdditivity.Parallel
import QIT.Channels.Diamond
import QIT.Information.Entropy.MutualInformationDPI

/-! # Small replacement noise on one subsystem -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped Kronecker ComplexOrder MatrixOrder
variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {p : ℝ}

def noiseMap (ρ : State A) (p : ℝ) : MatrixMap A A :=
  (1-p) • (Channel.idChannel A).map + p • (Channel.replacer ρ).map

theorem noise_cp (ρ : State A) (h : 0 ≤ p) (h' : p ≤ 1) :
    (noiseMap ρ p).IsCompletelyPositive :=
  Matrix.PosSemidef.add (Matrix.PosSemidef.smul (Channel.idChannel A).completelyPositive
    (sub_nonneg.mpr h')) (Matrix.PosSemidef.smul (Channel.replacer (a := A) ρ).completelyPositive h)

def noise (ρ : State A) (h : 0 ≤ p) (h' : p ≤ 1) : Channel A A where
  map := noiseMap ρ p
  completelyPositive := noise_cp ρ h h'
  tracePreserving X := by
    rw [noiseMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      trace_add, trace_smul,trace_smul, (Channel.idChannel A).tracePreserving,
      (Channel.replacer ρ).tracePreserving, ← add_smul, sub_add_cancel, one_smul]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (noise_cp ρ h h')

theorem noise_apply (ρ : State A) (h : 0 ≤ p) (h' : p ≤ 1) (X : CMatrix A) :
    (noise ρ h h').map X = (1-p) • X + p • (X.trace • ρ.matrix) := by
  change noiseMap ρ p X = _
  rw [noiseMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Channel.idChannel_map_eq_linearMap_id,LinearMap.id_apply,Channel.replacer_map]

def forget (ρ : State A) (C : Type) [Fintype C] [DecidableEq C] :
    MatrixMap (A × C) (A × C) where
  toFun X := ρ.matrix ⊗ₖ partialTraceA X
  map_add' _ _ := by rw [partialTraceA_add,kronecker_add]
  map_smul' t X := by rw [partialTraceA_smul,kronecker_smul]; rfl

theorem noise_ref (ρ : State A) (h : 0 ≤ p) (h' : p ≤ 1) (ω : State (A × C)) :
    ((noise ρ h h').prod (Channel.idChannel C)).applyState ω =
      State.binaryMix p ω (ρ.prod ω.marginalB) h h' := by
  have hm : ((noise ρ h h').prod (Channel.idChannel C)).map =
      (1-p) • (LinearMap.id : MatrixMap (A × C) (A × C)) + p • forget ρ C := by
    apply map_ext_prod
    intro X Y
    rw [Channel.prod_map_kronecker,noise_apply,Channel.idChannel_map_eq_linearMap_id,
      LinearMap.id_apply,Matrix.kronecker,add_kronecker,smul_kronecker,smul_kronecker,smul_kronecker,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,LinearMap.id_apply]
    change _ = _ + p • (ρ.matrix ⊗ₖ partialTraceA (X ⊗ₖ Y))
    change _ = _ + p • (ρ.matrix ⊗ₖ partialTraceA (X.kronecker Y))
    rw [partialTraceA_kronecker]
    change _ = _ + p • (ρ.matrix ⊗ₖ (X.trace • Y))
    rw [kronecker_smul]
  apply State.ext
  rw [binary_matrix]
  change ((noise ρ h h').prod (Channel.idChannel C)).map ω.matrix = _
  rw [hm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,LinearMap.id_apply]
  rfl

end MarginalCost

end StrongAdditivity
