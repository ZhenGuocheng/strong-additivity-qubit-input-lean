import StrongAdditivity.CommonBasis
import StrongAdditivity.AssemblePolar

/-! # Diagonal approximation for the two forms of a tree edge -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {R : I → SeqMat A} {U : SeqMat A} {v : I}
variable {C : ℝ} {F : I ⊕ Bool → SeqMat A}

namespace LogPartition
variable (h : LogPartition s P R v U)
include h

theorem scaled_edge (i : I) : s.Near (R i) (P.scaled (R i) * P.rounded) := by
  rw [SeqPinch.scaled_rounded h.positive]
  exact h.root_cut i

theorem scaled_close (i : I) :
    s.Near (R i * U) (P.scaled (R i) * P.pin U * P.rounded) := by
  rw [mul_assoc,← P.comm,← mul_assoc,SeqPinch.scaled_rounded h.positive]
  exact (h.left i).trans ((h.root_cut i).right h.V_poly)

variable [Fintype I]

theorem diagonalize (hc : ∀ j, HS (P.rounded j) ≤ C) :
    ∃ (Q : (j : ℕ) → BasisU (A j)) (Y Z : I → SeqMat A),
      (∀ i, VanishingHS (R i) (Y i)) ∧
      (∀ i, VanishingHS (R i * U) (Z i)) ∧
      (∀ i j, ∃ d, inFrame (Q j) (Y i j) = diagonal d) ∧
      ∀ i j, ∃ d, inFrame (Q j) (Z i j) = diagonal d := by
  obtain ⟨F,Q,g,z,hg,hz,hf,hp⟩ := h.family.common_basis hc
  let Y := fun i => F (.inl i) * P.rounded
  let Z := fun i => F (.inl i) * assembleUnitary F * P.rounded
  refine ⟨Q,Y,Z,fun i => (h.scaled_edge i).vanishing.trans (hf (.inl i)),
    fun i => (h.scaled_close i).vanishing.trans (assemble_product hp i),?_,?_⟩
  · intro i j
    dsimp only [Y,Pi.mul_apply]
    rw [inFrame_mul,hg,hz,Matrix.diagonal_mul_diagonal]
    exact ⟨_,rfl⟩
  · intro i j
    dsimp only [Z,Pi.mul_apply]
    rw [inFrame_mul,inFrame_mul,hg,hz,assemble_diag F j (hz j),
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact ⟨_,rfl⟩

end LogPartition

end StrongAdditivity
