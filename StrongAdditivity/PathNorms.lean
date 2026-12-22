import StrongAdditivity.RelativeProducts
import StrongAdditivity.LinkPaths
import StrongAdditivity.LinkTailCost
import StrongAdditivity.ActionRepresentatives

/-! # Both weighted norm estimates for a product of prescribed length -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {n r : ℕ}

theorem FrequencyPath.relative (h : w.FrequencyPath i k n P) (j : ℕ) :
    ‖relativeLink (w.block k j) (w.block i j) (P j)‖ ≤ (√((w.scale.x j)⁻¹))^n := by
  induction h with
  | nil i =>
    have he : (leftRoot (w.block i j))⁻¹ * leftRoot (w.block i j) = 1 :=
      congrFun (inv_root_seq w i) j
    rw [relativeLink,Pi.one_apply,Matrix.mul_one,he,pow_zero]
    rw [← Real.sqrt_one]
    exact gram_norm_le zero_le_one (by simp)
  | step m i τ ht =>
    rw [propagator_eq,connector_eq,pow_one]
    exact flow_compare (w.block_unit _ j) (w.block_unit _ j)
      (w.scale.pos j) (sample_compare_rev w m i j) (τ j)
  | @comp i k l r n Q P hq hp ih ih' =>
    rw [Pi.mul_apply,relative_product (w.block_unit k j),pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul ih ih' (norm_nonneg _) (by positivity))

theorem FrequencyPath.pathest (h : w.FrequencyPath i k n P) (j : ℕ) :
    let H := leftRoot (w.block i j)
    let G := leftRoot (w.block k j)
    ‖G⁻¹ * P j * H‖ ≤ (√((w.scale.x j)⁻¹))^n ∧
      ‖G * P j * H⁻¹‖ ≤ (√((w.scale.x j)⁻¹))^n := by
  refine ⟨h.relative j,?_⟩
  rw [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    root_inverse_adj (w.block_unit i j),(leftRoot_herm _).eq,← Matrix.mul_assoc]
  exact h.reverse.relative j

theorem FrequencyPath.moderate (h : w.FrequencyPath i k n P) :
    w.scale.Moderate (fun j => ‖relativeLink (w.block k j) (w.block i j) (P j)‖) := by
  apply ((DecayScale.Moderate.inv_scale w.scale).sqrt.pow n).of_bound
  exact Eventually.of_forall fun j => (abs_of_nonneg (norm_nonneg _)).trans_le (h.relative j)

end StrongAdditivity.Regulation.Samples
