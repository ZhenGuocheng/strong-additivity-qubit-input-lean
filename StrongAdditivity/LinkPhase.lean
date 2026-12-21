import StrongAdditivity.Regulation
import StrongAdditivity.PhaseTuple

/-! # One endpoint varies along a phase curve -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem linkPenalty_order {X Y E : CMatrix A} (hx : 0 ≤ X) (h : X ≤ Y) (he : 0 ≤ E)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (N : ℕ) :
    linkPenalty p q N X E ≤ linkPenalty p q N Y E := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (mixGain_mono hx h (smul_nonneg (pow_nonneg hp k) he))
  rw [mixGain_comm E, mixGain_comm E]
  exact mixGain_mono (smul_nonneg (pow_nonneg hp k) hx)
    (smul_le_smul_of_nonneg_left h (pow_nonneg hp k)) he

namespace Regulation
variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (u : Regulation I)
    (N : ℕ) (Y : I → Matrix D F ℂ) (i : I) {P : CMatrix F}

omit [DecidableEq F] in
theorem row_phase (hp : P.IsHermitian) (t : ℝ) :
    u.side u.row N Y ≤ u.side u.row N (vary Y i P t) := by
  have hx (j) := (posSemidef_self_mul_conjTranspose (Y j)).nonneg
  have h := u.row.sumPairs_change (X := fun j => Y j * (Y j)ᴴ)
    (Y := fun j => vary Y i P t j * (vary Y i P t j)ᴴ)
    (linkPenalty_comm u.p u.q N) i (fun j hj => by rw [vary_other Y i P t hj])
  rw [side,side,h,vary_same,phase_left (Y i) hp]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (linkPenalty_order (hx i)
    (le_add_of_nonneg_right (smul_nonneg (sq_nonneg t) (posSemidef_self_mul_conjTranspose _).nonneg))
    (hx _) u.p_pos.le u.q_pos.le N))

omit [DecidableEq D] in
theorem col_change (P : CMatrix F) (t : ℝ) :
    u.side u.col N (adjBlocks (vary Y i P t)) =
      u.side u.col N (adjBlocks Y) +
      (linkPenalty u.p u.q N ((vary Y i P t i)ᴴ * vary Y i P t i)
        ((Y (u.col.mate i))ᴴ * Y (u.col.mate i)) -
      linkPenalty u.p u.q N ((Y i)ᴴ * Y i) ((Y (u.col.mate i))ᴴ * Y (u.col.mate i))) := by
  simp only [side,adjBlocks, Matrix.conjTranspose_conjTranspose]
  apply Matching.sumPairs_change u.col (linkPenalty_comm u.p u.q N)
  intro j hj
  rw [vary_other Y i P t hj]

def colGradient (u : Regulation I) (N : ℕ) (Y : I → Matrix D F ℂ) (i : I) :=
  linkGradient u.p u.q N ((Y i)ᴴ * Y i) ((Y (u.col.mate i))ᴴ * Y (u.col.mate i))

theorem penalty_phase {δ : ℝ} (hδ : 0 < δ) (hy : δ • (1 : CMatrix F) ≤ (Y i)ᴴ * Y i)
    (hp : P.IsHermitian) :
    let X := (Y i)ᴴ * Y i
    let Z := phaseComm X P
    LowerCurve (fun t => u.penalty N (vary Y i P t))
      (trPair (u.colGradient N Y i) (P * X * P - Z * X⁻¹ * Z)) := by
  dsimp only
  have hx := pd_of_lower hδ hy
  have h := linkPenalty_variation hx
    (posSemidef_conjTranspose_mul_self (Y (u.col.mate i))).nonneg u.p_pos u.q_pos N
    (phaseComm_hermitian hx.isHermitian hp) (Q := P * ((Y i)ᴴ * Y i) * P) (fun t => by
      rw [← phase_right (Y i) hp]
      exact pd_of_lower hδ (phase_preserves (Y i) hδ.le hy hp t))
  apply h.compare
  refine Eventually.of_forall fun t => ?_
  rw [vary_zero,penalty,penalty,penalty, col_change,col_change,parabola_zero]
  have h₁ := u.row_phase N Y i hp t
  have h₂ := u.row_phase N Y i hp (-t)
  simp only [vary_same,phase_right (Y i) hp]
  linarith

end Regulation
end StrongAdditivity
