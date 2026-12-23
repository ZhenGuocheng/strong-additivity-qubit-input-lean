import StrongAdditivity.ActiveGap
import StrongAdditivity.ParallelSum
import StrongAdditivity.PhaseGram

/-! # Invertibility and inverse control on the old positive subspace -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

/-- The positive block of X+sT−μI on ran X, extended by identity on ker X. -/
def rangeBlock (X T : CMatrix A) (s μ : ℝ) :=
  kerPart X + X + s • (activePart X * T * activePart X) - μ • activePart X

theorem range_lower (hx : X.IsHermitian) (ht : 0 ≤ T) (hs : 0 ≤ s)
    (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X) (hm : μ ≤ δ/2) :
    (δ/2) • (1:CMatrix A) ≤ rangeBlock X T s μ := by
  have hp : (δ/2) • kerPart X ≤ kerPart X := by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (show δ/2 ≤ 1 by linarith only [hδ]) (ker_le hx).1
  have hq := (smul_le_smul_of_nonneg_right
    (show δ/2 + μ ≤ δ by linarith only [hm]) (active_le hx).1).trans hg
  have ht' : 0 ≤ activePart X * T * activePart X := by
    simpa only [active_herm hx] using
      ((nonneg_iff_posSemidef.mp ht).conjTranspose_mul_mul_same (activePart X)).nonneg
  rw [rangeBlock, le_sub_iff_add_le]
  refine le_trans ?_ (le_add_of_nonneg_right (smul_nonneg hs ht'))
  have h := add_le_add hp hq
  rw [add_smul,← add_assoc,← smul_add,activePart,add_comm (kerPart X),
    sub_add_cancel] at h
  exact h

theorem range_positive (hx : X.IsHermitian) (ht : 0 ≤ T) (hs : 0 ≤ s)
    (h₀ : 0 < δ) (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X) (hm : μ ≤ δ/2) :
    (rangeBlock X T s μ).PosDef :=
  pd_of_lower (half_pos h₀) (range_lower hx ht hs hδ hg hm)

def reducedInverse (X T : CMatrix A) (s μ : ℝ) :=
  activePart X * (rangeBlock X T s μ)⁻¹ * activePart X

theorem inverse_bounds (hx : X.IsHermitian) (ht : 0 ≤ T) (hs : 0 ≤ s)
    (h₀ : 0 < δ) (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X) (hm : μ ≤ δ/2) :
    0 ≤ reducedInverse X T s μ ∧
      reducedInverse X T s μ ≤ (δ/2)⁻¹ • (1 : CMatrix A) := by
  have hp := range_positive hx ht hs h₀ hδ hg hm
  have h := pd_inv_antitone (Matrix.PosDef.one.smul (half_pos h₀)) hp
    (range_lower hx ht hs hδ hg hm)
  have hi : (1 : CMatrix A)⁻¹ = 1 := by
    simpa only [Matrix.one_mul] using pd_mul_inv (Matrix.PosDef.one (n := A) (R := ℂ))
  rw [pd_inv_smul Matrix.PosDef.one (half_pos h₀),hi] at h
  constructor
  · simpa only [reducedInverse,active_herm hx] using
      (hp.inv.posSemidef.conjTranspose_mul_mul_same (activePart X)).nonneg
  have hu := conj_mono h (activePart X)
  rw [active_herm hx,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,active_idem hx] at hu
  exact hu.trans (smul_le_smul_of_nonneg_left (active_le hx).2 (by positivity))

end StrongAdditivity.IntegralProbe
