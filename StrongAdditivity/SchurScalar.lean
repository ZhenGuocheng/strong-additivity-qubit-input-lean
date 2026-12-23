import StrongAdditivity.SchurElimination
import StrongAdditivity.PureCompression

/-! # Rank-one Schur complement and the fourth-order remainder -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem schur_root_formula (hx : X.IsHermitian) (x : PureVector A) (hμ : 0 < μ)
    (hv : V ≠ 0) (he : (X+s • x.state.matrix)*V = μ • V)
    (hd : (rangeBlock X x.state.matrix s μ).PosDef)
    (hr : (reducedInverse X x.state.matrix s μ).IsHermitian) :
    μ = (s-s^2 * trPair x.state.matrix (reducedInverse X x.state.matrix s μ)) *
      trPair x.state.matrix (kerPart X) := by
  let T := x.state.matrix
  let U := kerPart X * V
  let γ := trPair T (reducedInverse X T s μ)
  have hu : U ≠ 0 := by
    intro h
    have hh := range_eliminate hx he hd
    rw [show kerPart X * V = 0 from h,Matrix.mul_zero,smul_zero,neg_zero] at hh
    apply hv
    rw [← split_space X V,hh,show kerPart X * V = 0 from h,add_zero]
  have hp : μ • U = (s-s^2*γ) • (kerPart X * T * U) := by
    have h := schur_identity hx he hd
    rw [pure_compress x hr,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← sub_smul] at h
    exact h
  have hn : T * U ≠ 0 := by
    intro h
    rw [Matrix.mul_assoc,h,Matrix.mul_zero,smul_zero] at hp
    exact hu ((smul_eq_zero.mp hp).resolve_left hμ.ne')
  have ha := pure_compress x (ker_herm hx)
  have h := congrArg (fun W => T * W) hp
  change T * (μ • U) = T * ((s-s^2*γ) • (kerPart X * T * U)) at h
  have hk : T * kerPart X * T = trPair T (kerPart X) • T := ha
  rw [Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc T (kerPart X * T) U,
    ← Matrix.mul_assoc T (kerPart X) T,hk,
    Matrix.smul_mul,smul_smul] at h
  exact (smul_left_injective ℝ hn) h

/-- In the paper's notation s here is the square of the amplitude.
The error is order s², hence order four in the amplitude. -/
theorem eigen_remainder (hx : X.IsHermitian) (x : PureVector A) (hs : 0 ≤ s)
    (h₀ : 0 < δ) (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X)
    (hμ : 0 < μ) (hm : μ ≤ δ/2) (hv : V ≠ 0)
    (he : (X+s • x.state.matrix)*V = μ • V) :
    0 ≤ s * trPair x.state.matrix (kerPart X) - μ ∧
    s * trPair x.state.matrix (kerPart X) - μ ≤ s^2 * (δ/2)⁻¹ := by
  have hp := range_positive hx x.state.pos.nonneg hs h₀ hδ hg hm
  obtain ⟨hl,hu⟩ := inverse_bounds hx x.state.pos.nonneg hs h₀ hδ hg hm
  have hi := schur_root_formula hx x hμ hv he hp (nonneg_iff_posSemidef.mp hl).isHermitian
  obtain ⟨h₁,h₂⟩ := pure_weight x hl hu
  obtain ⟨h₃,h₄⟩ := kernel_weight hx x
  have hc := mul_nonneg h₁ h₃
  have hb := (mul_le_of_le_one_right h₁ h₄).trans h₂
  constructor
  · linarith only [hi,mul_nonneg (sq_nonneg s) hc]
  · linarith only [hi,mul_le_mul_of_nonneg_left hb (sq_nonneg s)]

end StrongAdditivity.IntegralProbe
