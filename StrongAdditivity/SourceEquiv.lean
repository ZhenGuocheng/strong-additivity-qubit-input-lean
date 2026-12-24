import StrongAdditivity.SchmidtSource

/-! # Local changes of basis labels preserve both moments -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

def moveFrame (L : ReferenceIsometry I A) (e : A ≃ C) : ReferenceIsometry I C where
  matrix := L.matrix.submatrix e.symm id
  isometry := by
    ext i j
    have h := congrArg (fun M : CMatrix I => M i j) L.isometry
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
      id_eq] at h ⊢
    rw [← h]
    exact e.symm.sum_comp (fun a => star (L.matrix a i) * L.matrix a j)

def moveBasis {x : PureVector (A × B)} (s : SVDBasis (coeff x.amp))
    (e : A ≃ C) (f : B ≃ D) : SVDBasis (coeff (x.reindex (e.prodCongr f)).amp) where
  A := s.A
  L := moveFrame s.L e
  R := moveFrame s.R f
  d := s.d
  pos := s.pos
  eqn := by
    ext a b
    change coeff x.amp (e.symm a) (f.symm b) = _
    exact congrArg (fun M : Matrix A B ℂ => M (e.symm a) (f.symm b)) s.eqn

def Source.move (u : Source ρ) (e : A ≃ C) (f : B ≃ D) :
    Source (ρ.reindex (e.prodCongr f)) where
  I := u.I
  w := u.w
  x := fun i => (u.x i).reindex (e.prodCongr f)
  mix := by
    simp_rw [PureVector.reindex_state]
    rw [← Law.mix_reindex,u.mix]
  s := fun i => moveBasis (u.s i) e f

theorem Source.transfer (u : Source ρ) (h : LocallySame ρ σ) :
    ∃ v : Source σ, v.mean = u.mean ∧ v.variance = u.variance := by
  obtain ⟨e,f,rfl⟩ := h
  exact ⟨u.move e f,rfl,rfl⟩

end Preparation

end StrongAdditivity
