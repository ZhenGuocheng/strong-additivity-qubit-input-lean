import StrongAdditivity.CouplingSupport

/-! # The supported direction with vanishing marginal variations -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The first-order term changes the coupling and has zero partial
traces even when a single copy of the marginal is varied. -/
structure Direction (ρ : State A) (ω : State (A × A)) (K : CMatrix (A × A)) : Prop where
  change : K * (ρ.prod ρ).matrix = ω.matrix - (ρ.prod ρ).matrix
  left (X : CMatrix A) : partialTraceB (K * (X ⊗ₖ ρ.matrix)) = 0
  right (X : CMatrix A) : partialTraceA (K * (ρ.matrix ⊗ₖ X)) = 0
  supported : ∃ L, K = (ρ.prod ρ).matrix * L

theorem direction (ρ : State A) (ω : State (A × A))
    (hl : ω.marginalA = ρ) (hr : ω.marginalB = ρ) :
    ∃ K, Direction ρ ω K := by
  obtain ⟨R,hR,h,_⟩ := generalized_inverse ρ.pos.isHermitian
  let Q := R * ρ.matrix
  have hQ : ρ.matrix * Q = ρ.matrix := by rw [show Q = R * ρ.matrix from rfl,← Matrix.mul_assoc,h]
  let T := ρ.prod ρ
  let D := ω.matrix - T.matrix
  have ha : D * (Q ⊗ₖ (1:CMatrix A)) = D := by
    rw [show D = ω.matrix-T.matrix from rfl,Matrix.sub_mul,
      restrict_left ω (P := Q) (by rw [hl]; exact hQ), restrict_left T (P := Q) (by rw [show T.marginalA = ρ from prod_left _ _]; exact hQ)]
  have hb : D * ((1:CMatrix A) ⊗ₖ Q) = D := by
    rw [show D = ω.matrix-T.matrix from rfl,Matrix.sub_mul,
      restrict_right ω (P := Q) (by rw [hr]; exact hQ), restrict_right T (P := Q) (by rw [show T.marginalB = ρ from prod_right _ _]; exact hQ)]
  have he : (R ⊗ₖ R) * T.matrix = Q ⊗ₖ Q := by
    change (R ⊗ₖ R) * (ρ.matrix ⊗ₖ ρ.matrix) = _
    rw [← mul_kronecker_mul]
  have hf : D * (R ⊗ₖ R) * T.matrix = D := by
    rw [Matrix.mul_assoc,he,show Q ⊗ₖ Q = (Q ⊗ₖ (1:CMatrix A)) * ((1:CMatrix A) ⊗ₖ Q) by
      rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul],← Matrix.mul_assoc,ha,hb]
  refine ⟨D*(R ⊗ₖ R),hf,?_,?_,?_⟩
  · intro X
    rw [Matrix.mul_assoc,← mul_kronecker_mul]
    change partialTraceB (D * ((R * X) ⊗ₖ Q)) = _
    rw [show (R*X) ⊗ₖ Q = ((1:CMatrix A) ⊗ₖ Q) * ((R*X) ⊗ₖ (1:CMatrix A)) by
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one],← Matrix.mul_assoc,hb,trace_right]
    have hx : partialTraceB D = 0 := by
      dsimp only [D,T]
      rw [partialTraceB_sub,← State.marginalA_matrix,← State.marginalA_matrix,hl,prod_left,sub_self]
    rw [hx,Matrix.zero_mul]
  · intro X
    rw [Matrix.mul_assoc,← mul_kronecker_mul]
    change partialTraceA (D * (Q ⊗ₖ (R*X))) = _
    rw [show Q ⊗ₖ (R*X) = (Q ⊗ₖ (1:CMatrix A)) * ((1:CMatrix A) ⊗ₖ (R*X)) by
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one],← Matrix.mul_assoc,ha]
    change partialTraceA (D * (Matrix.kronecker (1:CMatrix A) (R*X))) = _
    rw [partialTraceA_mul_kronecker_one_right]
    have hx : partialTraceA D = 0 := by
      dsimp only [D,T]
      rw [partialTraceA_sub,← State.marginalB_matrix,← State.marginalB_matrix,hr,prod_right,sub_self]
    rw [hx,Matrix.zero_mul]
  · have hD : D.IsHermitian := ω.pos.isHermitian.sub T.pos.isHermitian
    have ht := congrArg Matrix.conjTranspose hf
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_kronecker,hR.eq,
      T.pos.isHermitian.eq,hD.eq] at ht
    refine ⟨((R ⊗ₖ R)*D)*(R ⊗ₖ R),?_⟩
    change _ = T.matrix * _
    rw [← Matrix.mul_assoc,ht]

end MarginalCost

end StrongAdditivity
