import StrongAdditivity.CentralFamily
import StrongAdditivity.VanishingHS

/-! # Reassembling both parts of the compressed unitary and its products -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {R : I → SeqMat A} {U : SeqMat A} {v : I}
variable {F : I ⊕ Bool → SeqMat A}

def assembleUnitary (F : I ⊕ Bool → SeqMat A) :=
  F (.inr true) + Complex.I • F (.inr false)

theorem assemble_diag (F : I ⊕ Bool → SeqMat A) (j : ℕ) {W : BasisU (A j)}
    {z : I ⊕ Bool → A j → ℂ} (hz : ∀ i, inFrame W (F i j) = diagonal (z i)) :
    inFrame W (assembleUnitary F j) =
      diagonal (fun a => z (.inr true) a + Complex.I * z (.inr false) a) := by
  simp only [assembleUnitary,Pi.add_apply,Pi.smul_apply,inFrame_add,inFrame_smul,hz]
  ext a b
  by_cases h : a = b <;> simp [h]

theorem assemble_pin (P : SeqPinch A) (R : I → SeqMat A) (U : SeqMat A) :
    assembleUnitary (normalizedSet P R U) = P.pin U := assemble _

theorem assemble_single (he : ∀ i, VanishingHS (normalizedSet P R U i * P.rounded)
    (F i * P.rounded)) :
    VanishingHS (P.pin U * P.rounded) (assembleUnitary F * P.rounded) := by
  have hh := (he (.inr true)).add ((he (.inr false)).smul Complex.I)
  rw [← assemble_pin P R U,assembleUnitary,assembleUnitary,add_mul,add_mul,
    smul_mul_assoc,smul_mul_assoc]
  exact hh

theorem assemble_product (he : ∀ i k, VanishingHS
    (normalizedSet P R U i * normalizedSet P R U k * P.rounded)
    (F i * F k * P.rounded)) (i : I) :
    VanishingHS (P.scaled (R i) * P.pin U * P.rounded)
      (F (.inl i) * assembleUnitary F * P.rounded) := by
  have hh := (he (.inl i) (.inr true)).add ((he (.inl i) (.inr false)).smul Complex.I)
  rw [← assemble_pin P R U]
  simp only [assembleUnitary,mul_add,mul_smul_comm,add_mul,smul_mul_assoc]
  exact hh

end StrongAdditivity
