import StrongAdditivity.FlagVector
import StrongAdditivity.Padding

/-! # A common flag acts by isometries on both coefficient spaces -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def commonFlag (I B : Type) [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] :
    ReferenceIsometry B (Option I × B) where
  matrix := Matrix.of (fun x y => if x.1 = none then (1 : CMatrix B) x.2 y else 0)
  isometry := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
    simp only [show j = i ↔ i = j from eq_comm]

theorem commonFlag_zero (K : I → Matrix B E ℂ) :
    flagged 0 K = transportBlocks K (commonFlag I B) (commonFlag I E) := by
  funext i
  ext ⟨x,b⟩ ⟨y,e⟩
  cases x <;> cases y <;>
    simp [flagged,flagProj,rankOneMatrix_apply,flagVector,
      transportBlocks,commonFlag,Matrix.mul_apply,Matrix.one_apply]

theorem J₀_flag_zero (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → Matrix D F ℂ) :
    J₀ (flagged 0 K) C Y = J₀ K C Y := by
  let L := commonFlag I B
  let R := commonFlag I E
  have he : combine (transportBlocks K L R) Y = (L.prod (reflIso D)).matrix *
      combine K Y * (R.prod (reflIso F)).matrixᴴ := by
    rw [combine, combine, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (L.matrix * K i * R.matrixᴴ) ⊗ₖ Y i =
      (L.matrix ⊗ₖ (1 : CMatrix D)) * (K i ⊗ₖ Y i) *
      (R.matrix ⊗ₖ (1 : CMatrix F))ᴴ
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [J₀, commonFlag_zero, he, G_isometries]
  rfl

theorem Jscalar_flag_zero (K : I → Matrix B E ℂ) (C : CMatrix I) (x : I → ℂ) :
    Jscalar (flagged 0 K) C x = Jscalar K C x := by
  let L := commonFlag I B
  let R := commonFlag I E
  have he : scalarCombine (transportBlocks K L R) x =
      L.matrix * scalarCombine K x * R.matrixᴴ := by
    simp only [scalarCombine,transportBlocks, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [Jscalar, commonFlag_zero, he, G_isometries]
  rfl

end StrongAdditivity
