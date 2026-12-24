import StrongAdditivity.ChannelSymmetry

/-! # Regrouping matrices and partial traces under tensor products -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem cp_relabel (e : A ≃ B) : (relabelMap e).IsCompletelyPositive := by
  let v : A × B → ℂ := fun i => if i.1 = e.symm i.2 then 1 else 0
  have h : (relabelMap e).choi = rankOneMatrix v := by
    ext i j
    change Matrix.single i.1 j.1 (1:ℂ) (e.symm i.2) (e.symm j.2) = _
    simp only [rankOneMatrix_apply,v,Matrix.single,Matrix.of_apply]
    split_ifs <;> simp_all
  rw [MatrixMap.IsCompletelyPositive,h]
  exact rankOneMatrix_pos _

theorem relabel_back (e : A ≃ B) (X : CMatrix A) :
    relabelMap e.symm (relabelMap e X) = X := by
  ext i j
  change X (e.symm (e i)) (e.symm (e j)) = X i j
  simp

def interlace (X : CMatrix (A × B)) (Y : CMatrix (C × D)) :=
  relabelMap (Equiv.prodProdProdComm A B C D) (X.kronecker Y)

theorem interlace_left (X : CMatrix (A × B)) (Y : CMatrix (C × D)) :
    partialTraceB (interlace X Y) = (partialTraceB X).kronecker (partialTraceB Y) := by
  ext i j
  change (∑ t : B × D, X (i.1,t.1) (j.1,t.1) * Y (i.2,t.2) (j.2,t.2)) =
    (∑ t : B, X (i.1,t) (j.1,t)) * ∑ u : D, Y (i.2,u) (j.2,u)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem interlace_right (X : CMatrix (A × B)) (Y : CMatrix (C × D)) :
    partialTraceA (interlace X Y) = (partialTraceA X).kronecker (partialTraceA Y) := by
  ext i j
  change (∑ t : A × C, X (t.1,i.1) (t.1,j.1) * Y (t.2,i.2) (t.2,j.2)) =
    (∑ t : A, X (t,i.1) (t,j.1)) * ∑ u : C, Y (u,i.2) (u,j.2)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem reindexed_left (e : A ≃ C) (f : B ≃ D) (X : CMatrix (A × B)) :
    partialTraceB (relabelMap (e.prodCongr f) X) = relabelMap e (partialTraceB X) := by
  ext i j
  unfold partialTraceB
  change (∑ t, X (e.symm i,f.symm t) (e.symm j,f.symm t)) =
    ∑ l, X (e.symm i,l) (e.symm j,l)
  exact Fintype.sum_equiv f.symm _ _ fun _ => rfl

theorem reindexed_right (e : A ≃ C) (f : B ≃ D) (X : CMatrix (A × B)) :
    partialTraceA (relabelMap (e.prodCongr f) X) = relabelMap f (partialTraceA X) := by
  ext i j
  change (∑ t, X (e.symm t,f.symm i) (e.symm t,f.symm j)) =
    ∑ l, X (l,f.symm i) (l,f.symm j)
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

variable {E : Type} [Fintype E] [DecidableEq E]

theorem interlace_ext {P Q : MatrixMap ((A × C) × (B × D)) E}
    (h : ∀ (X : CMatrix (A × B)) (Y : CMatrix (C × D)), P (interlace X Y) = Q (interlace X Y))
    (Z : CMatrix ((A × C) × (B × D))) : P Z = Q Z := by
  let e := Equiv.prodProdProdComm A B C D
  have hu : P.comp (relabelMap e) = Q.comp (relabelMap e) := map_ext_prod h
  have hv := DFunLike.congr_fun hu (relabelMap e.symm Z)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    show relabelMap e (relabelMap e.symm Z) = Z from relabel_back e.symm Z] at hv
  exact hv

end MarginalCost

end StrongAdditivity
