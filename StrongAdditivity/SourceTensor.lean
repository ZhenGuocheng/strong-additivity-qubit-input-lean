import StrongAdditivity.SchmidtSource
import StrongAdditivity.TensorFrame

/-! # Product ensembles and their singular bases -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open scoped Kronecker
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}

def joinKet (x : PureVector (A × B)) (y : PureVector (C × D)) :=
  (x.prod y).reindex (Equiv.prodProdProdComm A B C D)

theorem join_state (x : PureVector (A × B)) (y : PureVector (C × D)) :
    (joinKet x y).state = pairProd x.state y.state := by
  rw [joinKet,PureVector.reindex_state,PureVector.prod_state]
  rfl

theorem join_matrix (x : PureVector (A × B)) (y : PureVector (C × D)) :
    coeff (joinKet x y).amp = coeff x.amp ⊗ₖ coeff y.amp := rfl

def joinBasis {x : PureVector (A × B)} {y : PureVector (C × D)}
    (s : SVDBasis (coeff x.amp)) (t : SVDBasis (coeff y.amp)) :
    SVDBasis (coeff (joinKet x y).amp) where
  A := s.A × t.A
  L := s.L.prod t.L
  R := s.R.prod t.R
  d := fun j => s.d j.1 * t.d j.2
  pos := fun j => mul_pos (s.pos _) (t.pos _)
  eqn := by
    rw [join_matrix]
    conv_lhs => lhs; rw [s.eqn]
    conv_lhs => rhs; rw [t.eqn]
    rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul,
      diag_tensor,← Matrix.conjTranspose_kronecker]
    rfl

def jointLaw {J : Type} [Fintype J] (w : Law I) (v : Law J) : Law (I × J) :=
  ⟨fun ij => w ij.1 * v ij.2,fun _ => mul_nonneg (w.nonneg _) (v.nonneg _),by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,v.sum,mul_one,w.sum]⟩

omit [DecidableEq I] in
theorem joint_mix {J : Type} [Fintype J] (w : Law I) (v : Law J)
    (z : I × J → State A) :
    (jointLaw w v).mix z = w.mix fun i => v.mix fun j => z (i,j) := by
  apply State.ext
  simp only [Law.mix_matrix,Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
  rfl

namespace Source

def join (u : Source ρ) (v : Source σ) : Source (pairProd ρ σ) where
  I := u.I × v.I
  w := jointLaw u.w v.w
  x := fun ij => joinKet (u.x ij.1) (v.x ij.2)
  mix := by
    rw [joint_mix]
    simp_rw [join_state,← pairProd_mix_right,v.mix]
    rw [← pairProd_mix_left,u.mix]
  s := fun ij => joinBasis (u.s ij.1) (v.s ij.2)

end Source

end Preparation

end StrongAdditivity
