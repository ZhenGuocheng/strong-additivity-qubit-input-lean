import StrongAdditivity.CostShuffle

/-! # Tensoring completely positive maps on pairs of copies -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable (e : A × B ≃ C) (T : MatrixMap (A × A) (A × A)) (U : MatrixMap (B × B) (B × B))

def doubled : (A × A) × (B × B) ≃ C × C :=
  (Equiv.prodProdProdComm A A B B).trans (e.prodCongr e)

theorem twice_relabel (X : CMatrix (A × A)) (Y : CMatrix (B × B)) :
    relabelMap (doubled e) (X.kronecker Y) =
      relabelMap (e.prodCongr e) (interlace X Y) := rfl

theorem twice_kron (X Y : CMatrix A) (V W : CMatrix B) :
    relabelMap (doubled e) ((X.kronecker Y).kronecker (V.kronecker W)) =
      (relabelMap e (X.kronecker V)).kronecker (relabelMap e (Y.kronecker W)) := by
  ext i j
  exact mul_mul_mul_comm (X (e.symm i.1).1 (e.symm j.1).1) (Y (e.symm i.2).1 (e.symm j.2).1)
    (V (e.symm i.1).2 (e.symm j.1).2) (W (e.symm i.2).2 (e.symm j.2).2)

def parallelMap : MatrixMap (C × C) (C × C) :=
  (relabelMap (doubled e)).comp ((T.kron U).comp (relabelMap (doubled e).symm))

theorem parallel_cp (ht : T.IsCompletelyPositive) (hu : U.IsCompletelyPositive) :
    (parallelMap e T U).IsCompletelyPositive :=
  MatrixMap.isCompletelyPositive_comp _ _ (cp_relabel _) (MatrixMap.isCompletelyPositive_comp _ _
    (MatrixMap.isCompletelyPositive_kron _ _ ht hu) (cp_relabel _))

theorem parallel_apply (X Y : CMatrix A) (V W : CMatrix B) :
    parallelMap e T U
      ((relabelMap e (X.kronecker V)).kronecker (relabelMap e (Y.kronecker W))) =
      relabelMap (e.prodCongr e) (interlace (T (X.kronecker Y)) (U (V.kronecker W))) := by
  rw [← twice_kron,parallelMap,LinearMap.comp_apply,LinearMap.comp_apply,relabel_back,
    MatrixMap.kron_apply_kronecker,twice_relabel]

def sendLeft (ρ : State A) (T : MatrixMap (A × A) (A × A)) : MatrixMap A A where
  toFun X := partialTraceB (T (X.kronecker ρ.matrix))
  map_add' X Y := by rw [Matrix.kronecker,add_kronecker,map_add,partialTraceB_add]
  map_smul' r X := by rw [Matrix.kronecker,smul_kronecker,map_smul,partialTraceB_smul]; rfl

def sendRight (ρ : State A) (T : MatrixMap (A × A) (A × A)) : MatrixMap A A where
  toFun X := partialTraceA (T (ρ.matrix.kronecker X))
  map_add' X Y := by rw [Matrix.kronecker,kronecker_add,map_add,partialTraceA_add]
  map_smul' r X := by rw [Matrix.kronecker,kronecker_smul,map_smul,partialTraceA_smul]; rfl

def out (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    MatrixMap (A × B) A where
  toFun := partialTraceB
  map_add' := partialTraceB_add
  map_smul' := partialTraceB_smul

end MarginalCost

end StrongAdditivity
