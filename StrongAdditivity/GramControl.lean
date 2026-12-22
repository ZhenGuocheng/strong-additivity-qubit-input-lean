import StrongAdditivity.ProbeGramPath

/-! # Relative order of the two Gram coefficients for each probe -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind}

structure Controlled (m : LinkKind) (Y : I → CMatrix A) (i k : I) (c L : ℝ) : Prop where
  one : 1 ≤ L
  row : m = .row → baseGram Y i k c true ≤ L • baseGram Y i k c false

theorem Controlled.gram (hh : Controlled m Y i k c L) :
    let F := baseFactor Y i k c
    RelativeOrder (F*Fᴴ) (linGram m F) (2*L) ∧
    RelativeOrder (F*Fᴴ) (quadGram m F) (2*L) := by
  let F := baseFactor Y i k c
  have hL := hh.one
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  cases m
  · have hm : (jump A * F) * (jump A * F)ᴴ ≤ L • (F * Fᴴ) := by
      rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (jump A) F Fᴴ]
      unfold F
      rw [base_square,jump_second]
      have he : L • labelOp (baseGram Y i k c) =
          labelOp (fun b => L • baseGram Y i k c b) := by
        apply tile_ext
        intro b e
        by_cases h : b = e <;> simp [tile_label,h]
      rw [he]
      apply labelOp_mono
      intro b
      cases b
      · exact hh.row rfl
      · exact smul_nonneg h₀ (smul_nonneg (sq_nonneg _)
          (posSemidef_self_mul_conjTranspose (Y k)).nonneg)
    exact ⟨cross_relative hm hL,square_relative hm hL⟩
  · have h := (posSemidef_self_mul_conjTranspose F).nonneg
    refine ⟨(right_cross F (jump A) jump_norm).weaken h (by linarith),?_⟩
    have hn := smul_nonneg (show 0 ≤ 2*L by positivity) h
    exact ⟨by positivity,(neg_smul _ _).le.trans (neg_nonpos.mpr hn),hn⟩

end StrongAdditivity.IntegralProbe
