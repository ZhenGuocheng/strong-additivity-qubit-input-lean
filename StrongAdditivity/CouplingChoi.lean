import StrongAdditivity.TraceOrder
import QIT.Core.Pure

/-! # Choi domination for a direction supported on the output state -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open scoped ComplexOrder MatrixOrder Kronecker
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
open scoped Matrix.Norms.L2Operator

def column (K : CMatrix A) (i : A × A) : ℂ := K i.2 i.1

theorem column_mul (L K : CMatrix A) :
    column (L*K) = ((1:CMatrix A) ⊗ₖ L) *ᵥ column K := by
  funext i
  simp [column,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Matrix.mul_apply]

omit [DecidableEq A] in
theorem rank_conj (U : CMatrix A) (v : A → ℂ) :
    rankOneMatrix (U *ᵥ v) = U * rankOneMatrix v * Uᴴ := by
  rw [rankOneMatrix,rankOneMatrix,mul_vecMulVec,vecMulVec_mul]
  exact congrArg (vecMulVec (U *ᵥ v)) (star_mulVec U v)

theorem column_bound (ρ : State A) (L : CMatrix A) :
    ∃ c : ℝ, 0 < c ∧ rankOneMatrix (column (ρ.matrix * L)) ≤
      (2*c) • ((1:CMatrix A) ⊗ₖ ρ.matrix) := by
  let R := CFC.sqrt ρ.matrix
  let S := (1:CMatrix A) ⊗ₖ R
  let Z := rankOneMatrix (column (R*L))
  have hr := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
  have he : R*R = ρ.matrix := CFC.sqrt_mul_sqrt_self _ ρ.pos.nonneg
  have hs : S*Sᴴ = (1:CMatrix A) ⊗ₖ ρ.matrix := by
    dsimp only [S]
    rw [conjTranspose_kronecker,conjTranspose_one,hr.eq,
      ← mul_kronecker_mul,Matrix.one_mul,he]
  have hu : Z ≤ ‖Z‖ • (1 : CMatrix (A × A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self Z
      (Matrix.isHermitian_iff_isSelfAdjoint.mp (rankOneMatrix_pos _).isHermitian)
  have ht := conj_mono (hu.trans (le_add_of_nonneg_right (zero_le_one :
    (0:CMatrix (A × A)) ≤ 1))) Sᴴ
  rw [conjTranspose_conjTranspose, show ‖Z‖ • (1:CMatrix (A × A)) + 1 = (‖Z‖+1) •
      (1:CMatrix (A × A)) by rw [add_smul,one_smul],
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hs] at ht
  refine ⟨(‖Z‖+1)/2,by positivity,?_⟩
  rw [show 2*((‖Z‖+1)/2) = ‖Z‖+1 by ring, ← he,Matrix.mul_assoc,column_mul R,
    rank_conj,he]
  exact ht

end MarginalCost

end StrongAdditivity
