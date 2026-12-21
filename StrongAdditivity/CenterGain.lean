import StrongAdditivity.CenteredDirection
import StrongAdditivity.GainProfile
import StrongAdditivity.CostBudget

/-! # Uniform logarithmic comparison for an assembled matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

open scoped Kronecker

def centerFactor (I : Type) [Fintype I] (b m r : ℝ) :=
  let T := (Fintype.card I : ℝ)^2 * (m+1)
  (2+r+b*T) + √(Fintype.card I) * (2+r+T)

namespace GainMap
variable {S : GainMap I} {Y Z : I → Matrix D F ℂ} {r t : ℝ}

omit [DecidableEq F] in
theorem left_center (S : GainMap I) (Y Z : I → Matrix D F ℂ) {P : CMatrix D} (hp : P.PosDef) :
    S.leftLog Y Z =
      (logLeft (combine S.K Y) - cfc Real.log ((1 : CMatrix S.B) ⊗ₖ P)) * combine S.K Z -
      combine S.K (fun i => (logLeft (Y i) - cfc Real.log P) * Z i) := by
  have he : cfc Real.log ((1 : CMatrix S.B) ⊗ₖ P) * combine S.K Z =
      combine S.K (fun i => cfc Real.log P * Z i) := by
    rw [cfc_tensor_one_left S.B hp.isHermitian, combine_tensor, Matrix.mul_sum, combine_tensor]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have he' : (fun i => (logLeft (Y i) - cfc Real.log P) * Z i) =
      (fun i => logLeft (Y i) * Z i) - (fun i => cfc Real.log P * Z i) :=
    funext fun _ => Matrix.sub_mul _ _ _
  rw [leftLog,Matrix.sub_mul,he,he',combine_sub]
  abel

omit [DecidableEq F] in
theorem left_small [Nonempty D] [Nonempty I] (hr : 0 ≤ r)
    (hz : ∀ i, Z i * (Z i)ᴴ ≤ r • (Y i * (Y i)ᴴ))
    (hc : combine S.K Z * (combine S.K Z)ᴴ ≤ r • (combine S.K Y * (combine S.K Y)ᴴ))
    (ht : 0 < t) (ht' : t ≤ 1) (he : √(tupleMass Z) ≤ t) :
    HS (S.leftLog Y Z) ≤ centerFactor I (Fintype.card S.B) (tupleMass Y) r * √t := by
  obtain ⟨P,hp,htr,hy,_,hy',_⟩ := common_reference S.K
    (fun i => (S.orthogonal.weight i).trans_le (S.bounded i)) Y 0
  rw [tupleMass_zero_blocks,add_zero] at htr
  have hp' := (PosDef.one : (1 : CMatrix S.B).PosDef).kronecker hp
  have h₁ := centered_direction hp' hy' hr hc ht ht'
    ((S.orthogonal.HS_le S.bounded Z).trans he)
  rw [reference_trace] at h₁
  let W := fun i => (logLeft (Y i) - cfc Real.log P) * Z i
  have h₂ (i : I) : HS (W i) ≤ (2 + r + P.trace.re) * √t :=
    centered_direction hp (hy i) hr (hz i) ht ht' ((HS_le_mass Z i).trans he)
  have h₃ := (S.orthogonal.HS_le S.bounded W).trans (Real.sqrt_le_sqrt (tupleMass_le h₂))
  have hp₀ : 0 ≤ P.trace.re := hp.posSemidef.trace_nonneg.1
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at h₃
  rw [S.left_center Y Z hp]
  apply (HS_sub _ _).trans
  apply (add_le_add h₁ h₃).trans_eq
  rw [htr,centerFactor]
  ring

omit [DecidableEq D] in
theorem adj_leftLog (S : GainMap I) (Y Z : I → Matrix D F ℂ) :
    S.adj.leftLog (adjBlocks Y) (adjBlocks Z) = (S.rightLog Y Z)ᴴ := by
  rw [leftLog,rightLog,conjTranspose_sub,conjTranspose_mul,(logRight_herm _).eq,
    ← combine_adj S.K (fun i => Z i * logRight (Y i))]
  dsimp only [adj]
  rw [combine_adj,combine_adj]
  unfold logLeft logRight
  rw [conjTranspose_conjTranspose]
  congr 1
  apply congrArg (combine (adjBlocks S.K))
  funext i
  simp only [adjBlocks,conjTranspose_conjTranspose,conjTranspose_mul]
  rw [show (cfc Real.log ((Y i)ᴴ * Y i))ᴴ = _ from (logRight_herm (Y i)).eq]
  rfl

end GainMap
end StrongAdditivity
