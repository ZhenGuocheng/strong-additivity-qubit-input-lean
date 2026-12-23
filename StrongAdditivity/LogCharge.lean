import StrongAdditivity.RoofSupporting
import StrongAdditivity.DiagonalTests

/-! # The supporting Hermitian test and the diagonal logarithms of the outcomes -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped ComplexOrder MatrixOrder
variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem kl_support (Φ : Channel I B) {p : Law I} (hp : ∀ i, 0 < p i)
    (ρ : State I) (hr : ρ.matrix.rank = Fintype.card I) :
    ∃ H : CMatrix I, H.IsHermitian ∧ charge H ρ.matrix = klRoof Φ p ρ ∧
      (∀ σ : State I, charge H σ.matrix ≤ klRoof Φ p σ) ∧
      ∀ x : PureVector I, charge H x.state.matrix ≤ penalized Φ p x := by
  have hg := penalized_continuous Φ hp
  obtain ⟨L,hL,hb⟩ := roof_support hg hr
  obtain ⟨H,hH,he⟩ := hermitian_cost L
  have hh (σ : State I) : charge H σ.matrix ≤ klRoof Φ p σ :=
    (he _ σ.pos.isHermitian).trans_le (hb σ)
  exact ⟨H,hH,(he _ ρ.pos.isHermitian).trans hL,hh,
    fun x => (hh x.state).trans (roof_pure_le hg x)⟩

def logCharge (H : CMatrix I) (p : Law I) : CMatrix I :=
  -H - diagC (fun i => Real.log (p i))

theorem logCharge_herm {H : CMatrix I} (h : H.IsHermitian) (p : Law I) :
    (logCharge H p).IsHermitian := h.neg.sub (diagC_herm _)

theorem logCharge_value (H : CMatrix I) (p : Law I) (σ : State I) :
    charge (logCharge H p) σ.matrix =
      -charge H σ.matrix - ∑ i, diagProb σ i * Real.log (p i) := by
  rw [← charge_diag (fun i => Real.log (p i))]
  simp only [logCharge,charge,Matrix.sub_mul,Matrix.neg_mul,Matrix.trace_sub,Matrix.trace_neg,
    Complex.sub_re,Complex.neg_re]

theorem logCharge_scalar (V : ReferenceIsometry I (B × E)) (H : CMatrix I)
    {p : Law I} (hp : ∀ i, 0 < p i) (x : PureVector I) :
    scalarObjective V (logCharge H p) x = charge H x.state.matrix - penalized V.outputChannel p x := by
  rw [scalarObjective,logCharge_value,penalized,divergence_identity _ _ hp]
  ring

theorem logCharge_blocks (V : ReferenceIsometry I (B × E)) (H : CMatrix I)
    (y : PureVector (I × (D × F))) :
    blockObjective V (logCharge H (outcome y)) y =
      charge H y.state.marginalA.matrix - jointEnt V y + retained y := by
  rw [blockObjective,logCharge_value,diag_eq_outcome,shannon]
  ring

end StrongAdditivity
