import StrongAdditivity.RowAlignment
import StrongAdditivity.LocalLift

/-! # A change of basis on each of the last two registers -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {T B E : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

def asIso (U : BasisU E) : ReferenceIsometry E E := ⟨U, U.2.1⟩

def transposeIso (V : BasisU T) : ReferenceIsometry T T where
  matrix := (V : CMatrix T)ᵀ
  isometry := by
    change (V : CMatrix T)ᴴᵀ * (V : CMatrix T)ᵀ = 1
    rw [← Matrix.transpose_mul, ← Matrix.star_eq_conjTranspose, V.2.2, Matrix.transpose_one]

def measureRight (V : BasisU T) (y : PureVector ((B × E) × T)) :=
  (transposeIso V).applyPureVector (y.reindex (Equiv.prodComm _ _))

theorem measureRight_state (V : BasisU T) (y : PureVector ((B × E) × T)) :
    (measureRight V y).state.marginalB = y.state.marginalA := by
  rw [measureRight, apply_right, PureVector.reindex_state]
  exact flip_right y.state

theorem measureRight_amp (U : BasisU E) (V : BasisU T)
    (z : PureVector ((B × E) × T)) (i : B) (j : E) (k : T) :
    (measureRight V (((reflIso B).prod (asIso U)).applyPureVector z)).amp (k,i,j) =
      ((U : CMatrix E) * Matrix.of (fun a b => z.amp ((i,a),b)) * (V : CMatrix T)) j k := by
  simp [measureRight, ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp,
    PureVector.reindex_amp, transposeIso, asIso, ReferenceIsometry.prod, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.mul_apply, reflIso, Matrix.one_apply, ite_mul, mul_comm]

end StrongAdditivity
