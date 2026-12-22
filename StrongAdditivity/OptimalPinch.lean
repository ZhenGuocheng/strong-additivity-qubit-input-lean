import StrongAdditivity.PositiveParts
import StrongAdditivity.SignChange

/-! # Pinching at an extremizer without changing the block dimension -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


variable {A : Type} [Fintype A] [DecidableEq A]

theorem pinch {u : Price} {c : ℝ} {T : Grid A} {P : Cell → BasisU A}
    (hu : Upper u c A) (ht : Optimal u c T) (ha : Aligned T P) (hn : T ≠ 0)
    (s : Finset A) :
    ∃ S : Grid A, Optimal u c S ∧ Aligned S P ∧ S ≠ 0 ∧ Cleared s S.1 ∧ Cleared s S.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,ht,ha,hn,by simp [Cleared],by simp [Cleared]⟩
  | @insert a s _ ih =>
    obtain ⟨S,hs,hb,hS,h₁,h₂⟩ := ih
    have he : Optimal u c (conjugate (flipAt a) S) := rotate_optimal _ _ _ _ hs
    have hf := hb.flip a
    exact ⟨S + conjugate (flipAt a) S,optimal_add hu hs he hb hf,hb.add hf,hb.add_ne hf hS,
      h₁.step a,h₂.step a⟩

def fiber (X : Side A) (a : A) : CMatrix Bit :=
  Matrix.of fun i j => X (i,a) (j,a)

theorem Cleared.diagonal {X : Side A} (h : Cleared Finset.univ X) :
    Matrix.blockDiagonal (fiber X) = X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases he : a = b
  · subst b
    simp [fiber]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ he]
    exact (h (i,j) a (Finset.mem_univ _) b he).symm

theorem positive_diagonal {u : Price} {T : Grid A} (ht : 0 < u.score T) :
    ∃ L B : A → CMatrix Bit, 0 < u.score (Matrix.blockDiagonal L, Matrix.blockDiagonal B) := by
  obtain ⟨c,hc,hu,W,hw,hW⟩ := positive_peak ht
  obtain ⟨V,P,hv,hV,ha⟩ := aligned_peak hW
  have hn : V ≠ 0 := by
    intro he
    rw [he,hw] at hv
    simp [size,hsSq] at hv
  obtain ⟨S,hs,_,hS,h₁,h₂⟩ := pinch hu hV ha hn Finset.univ
  refine ⟨fiber S.1,fiber S.2,?_⟩
  rw [h₁.diagonal,h₂.diagonal,Prod.mk.eta,show u.score S = _ from hs]
  exact mul_pos hc ((size_nn S).lt_of_ne fun he => hS (eq_zero he.symm))

end StrongAdditivity.Binary
