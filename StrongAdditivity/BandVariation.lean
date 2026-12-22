import StrongAdditivity.LinkIntegralVariation
import StrongAdditivity.LinkTotal
import StrongAdditivity.PhaseDomain

/-! # The phase inequality with both continuous gradients -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {δ : ℝ} {Y : I → CMatrix A} {P : CMatrix A}

def leftT (u : Regulation I) (Y : I → CMatrix A) (i : I) :=
  gradient (rowG Y i) (rowG Y (u.row.mate i))

def rightT (u : Regulation I) (Y : I → CMatrix A) (i : I) :=
  gradient (colG Y i) (colG Y (u.col.mate i))

omit [DecidableEq I] [Fintype I] in
theorem leftT_pos (u : Regulation I) (hδ : 0 < δ) (hy : GramFloor δ Y) (i : I) :
    0 ≤ leftT u Y i :=
  gradient_nonneg (pd_of_lower hδ (hy i).1) (rowG_pos _ _)

omit [DecidableEq I] [Fintype I] in
theorem rightT_pos (u : Regulation I) (hδ : 0 < δ) (hy : GramFloor δ Y) (i : I) :
    0 ≤ rightT u Y i :=
  gradient_nonneg (pd_of_lower hδ (hy i).2) (colG_pos _ _)

/-- The two terms on the right use the quadratic and the linear pieces
of the same right Gram variation. The left Gram has no linear term. -/
theorem band_variation (u : Regulation I) (hδ : 0 < δ) (hy : GramFloor δ Y)
    (i : I) (hp : P.IsHermitian) :
    let X := colG Y i
    let Z := phaseComm X P
    let W := phaseDir (Y i) P
    LowerCurve (fun t => penalty u (vary Y i P t) (Ioc 0 1))
      (trPair (leftT u Y i) (W * Wᴴ) +
        trPair (rightT u Y i) (P * X * P - Z * X⁻¹ * Z)) := by
  let W := phaseDir (Y i) P
  have hx : (colG Y i).PosDef := pd_of_lower hδ (hy i).2
  have hq : (P * colG Y i * P).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hp.eq,hx.isHermitian.eq,Matrix.mul_assoc]
  have hr := link_variation hδ (colG_pos Y (u.col.mate i))
    (phaseComm_hermitian hx.isHermitian hp) hq (fun t => by
      rw [colG,← phase_right (Y i) hp]
      exact phase_preserves _ hδ.le (hy i).2 hp t)
  have hww := posSemidef_self_mul_conjTranspose W
  have hl := link_variation (X := rowG Y i) hδ (rowG_pos Y (u.row.mate i))
    (show (0 : CMatrix A).IsHermitian from isHermitian_zero) hww.isHermitian (fun t => by
      rw [parabola,smul_zero,add_zero]
      exact (hy i).1.trans (le_add_of_nonneg_right (smul_nonneg (sq_nonneg _) hww.nonneg)))
  simp only [Matrix.zero_mul,sub_zero] at hl
  apply (hl.add hr).compare
  refine Eventually.of_forall fun t => ?_
  rw [vary_zero,link_change u i (fun _ => vary_other Y i P t),link_change u i (fun _ => vary_other Y i P (-t))]
  simp only [parabola_zero]
  simp only [rowG,colG,vary_same,phase_right (Y i) hp,
    phase_left (Y i) hp,parabola,smul_zero,add_zero,W]
  linarith

theorem penalty_phase (u : Regulation I) (hδ : 0 < δ) (hy : GramFloor δ Y)
    (i : I) (hp : P.IsHermitian) :
    let X := colG Y i
    let Z := phaseComm X P
    LowerCurve (fun t => penalty u (vary Y i P t) (Ioc 0 1))
      (trPair (rightT u Y i) (P * X * P - Z * X⁻¹ * Z)) := by
  apply (band_variation u hδ hy i hp).weaken
  apply le_add_of_nonneg_left
  exact trPair_nonneg (leftT_pos u hδ hy i) (posSemidef_self_mul_conjTranspose _).nonneg

end StrongAdditivity.IntegralProbe
