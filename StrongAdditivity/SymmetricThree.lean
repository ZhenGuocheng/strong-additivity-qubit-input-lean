import StrongAdditivity.ThreeFrames
import StrongAdditivity.RankOne

/-! # The symmetric three-qubit subspace and its normalized weight vectors -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

def wt (b d f : Q) : ℕ := b.val + d.val + f.val

def amp3 (j : E) (b d f : Q) :=
  if wt b d f = j.val then (if j = 0 ∨ j = 3 then (1:ℂ) else invRoot 3) else 0

def tripleBasis (j : E) : Matrix Q (Q × Q) ℂ := Matrix.of fun b p => amp3 j b p.1 p.2

set_option maxHeartbeats 800000 in
theorem triple_inner (i j : E) :
    hsInner (tripleBasis i) (tripleBasis j) = (1 : CMatrix E) i j := by
  rw [hsInner_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [tripleBasis,amp3,wt,Fintype.sum_prod_type,Q,Fin.sum_univ_succ] <;>
      ring_nf <;> norm_num [invRoot_sq]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  rintro ⟨d,f⟩ _
  change star (amp3 i b d f) * amp3 j b d f = 0
  by_cases e : wt b d f = i.val
  · have hn : wt b d f ≠ j.val := fun he => h (Fin.ext (e.symm.trans he))
    simp [amp3,hn]
  · simp [amp3,e]

def U : ReferenceIsometry E (Q × Q × Q) := isometryOfFrame tripleBasis triple_inner

theorem U_entry (b d f : Q) (j : E) : U.matrix (b,d,f) j = amp3 j b d f := rfl

def environmentFirst : ((Q × E) × (Q × Q)) ≃ E × (Q × Q × Q) where
  toFun x := (x.1.2,x.1.1,x.2)
  invFun x := ((x.2.1,x.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def weightSymmetric (v : Q × Q × Q → ℂ) : Prop :=
  ∀ a b c d e f : Q, wt a b c = wt d e f → v (a,b,c) = v (d,e,f)

theorem symmetric_U (z : E → ℂ) : weightSymmetric (U.matrix *ᵥ z) := by
  intro a b c d e f h
  simp only [Matrix.mulVec,dotProduct,U_entry,amp3,h]

theorem symmetric_support (v : Q × Q × Q → ℂ) :
    v ∈ supp (frameState U) ↔ weightSymmetric v := by
  rw [frame_support,mem_imageSpace]
  constructor
  · rintro ⟨z,_,rfl⟩
    exact symmetric_U z
  intro h
  let z : E → ℂ := ![v (0,0,0),3 * invRoot 3 * v (0,0,1),3 * invRoot 3 * v (0,1,1),v (1,1,1)]
  refine ⟨z,Submodule.mem_top,?_⟩
  funext ⟨b,d,f⟩
  have e₁ := h 0 1 0 0 0 1 rfl
  have e₂ := h 1 0 0 0 0 1 rfl
  have e₃ := h 1 0 1 0 1 1 rfl
  have e₄ := h 1 1 0 0 1 1 rfl
  fin_cases b <;> fin_cases d <;> fin_cases f <;>
    norm_num [Matrix.mulVec,dotProduct,U_entry,amp3,wt,E,Fin.sum_univ_succ,z,e₁,e₂,e₃,e₄] <;>
    ring_nf <;> norm_num [invRoot_sq] <;> ring

end StrongAdditivity.RankThree
