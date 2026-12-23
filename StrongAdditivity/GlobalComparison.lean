import StrongAdditivity.TreeGauge
import StrongAdditivity.PathGram
import StrongAdditivity.PathNorms

/-! # Comparison of all Gram matrices in common coordinates -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}

namespace TreeFrame
variable (T : w.TreeFrame v)

def A (i : I) (j : ℕ) := inFrame ((T.unit i).basis j) (w.block i j * (w.block i j)ᴴ)

theorem H_frame (i : I) (j : ℕ) :
    T.H i j = inFrame ((T.unit i).basis j) (leftRoot (w.block i j)) := by
  rw [H,seqConj,seqAdj_adj]
  rfl

theorem H_sq (i : I) (j : ℕ) : T.H i j * T.H i j = T.A i j := by
  rw [H_frame,← inFrame_mul,leftRoot_sq,A]

theorem A_base (j : ℕ) : T.A v j = w.block v j * (w.block v j)ᴴ := by
  rw [← T.H_sq,T.at_base]
  exact leftRoot_sq _

/-- The exponent is twice the diameter of the cut chain. -/
theorem globalcomp (i : I) (j : ℕ) :
    let M := √((w.scale.x j)⁻¹)
    T.A i j ≤ (M^(Fintype.card I - 1))^2 • T.A v j ∧ T.A v j ≤ (M^(Fintype.card I - 1))^2 • T.A i j := by
  obtain ⟨n,hn,hp⟩ := T.path i
  have hM : 1 ≤ √((w.scale.x j)⁻¹) := by
    rw [Real.one_le_sqrt]
    exact (one_le_inv₀ (w.scale.pos j)).mpr (w.scale.small j)
  have he := pow_le_pow_right₀ hM hn
  have hr := relative_gram (w.block_unit v j) ((hp.reverse.relative j).trans he)
  have hf := relative_gram (w.block_unit i j) ((hp.relative j).trans he)
  rw [seqAdj,Matrix.conjTranspose_conjTranspose] at hr
  dsimp only
  rw [T.A_base]
  refine ⟨hr,?_⟩
  have hu : (T.L i j)ᴴ * T.L i j = 1 := congrFun (T.unit i).left j
  have hh := conj_mono hf (T.L i j)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul] at hh
  exact hh

end TreeFrame

end StrongAdditivity.Regulation.Samples
