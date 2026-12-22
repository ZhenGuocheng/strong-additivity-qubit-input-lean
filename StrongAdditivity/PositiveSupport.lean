import StrongAdditivity.TraceTail
import StrongAdditivity.SpectralCut

/-! # Testing the positive part against its support and comparing two nearby traces -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

variable {U : BasisU A} {d : A → ℝ}

theorem diag_pair (hf : inFrame U H = realDiag d) (T : CMatrix A) :
    trPair H T = ∑ i, d i * expectation U i T := by
  rw [trPair,← inFrame_trace U,inFrame_mul,hf,Matrix.trace,Complex.re_sum]
  simp only [Matrix.diag_apply,realDiag,Matrix.diagonal_mul,Complex.re_ofReal_mul,expectation]

def activeCut (U : BasisU A) (d : A → ℝ) :=
  cut U (Finset.univ.filter fun i => 0 < d i)

theorem active_effect (U : BasisU A) (d : A → ℝ) :
    0 ≤ activeCut U d ∧ activeCut U d ≤ 1 :=
  ⟨cut_positive U _,cut_mono U _⟩

theorem active_pair (U : BasisU A) (d : A → ℝ) (T : CMatrix A) :
    trPair (activeCut U d) T = ∑ i, if 0 < d i then expectation U i T else 0 := by
  unfold activeCut
  rw [diag_pair (frame_cut _ _)]
  simp [ite_mul]

theorem positive_frame (hf : inFrame U H = realDiag d) :
    inFrame U H⁺ = realDiag (fun i => if 0 < d i then d i else 0) := by
  rw [CFC.posPart_def,cfcₙ_eq_cfc,frame_cfc hf]
  congr 1
  ext i
  simp only [posPart_def]
  split
  · apply max_eq_left; linarith
  · apply max_eq_right; linarith

theorem active_exact (hf : inFrame U H = realDiag d) :
    trPair (activeCut U d) H = H⁺.trace.re := by
  rw [active_pair,← expectation_sum U]
  exact Finset.sum_congr rfl fun i _ => by
    rw [expectation_diag U i hf,expectation_diag U i (positive_frame hf)]

theorem minorant {P : CMatrix A} (hp : 0 ≤ P) (hp' : P ≤ 1) (hh : H.IsHermitian) :
    trPair P H ≤ H⁺.trace.re := by
  refine (trPair_mono hp (self_le_positive hh)).trans ?_
  rw [trPair_comm]
  have h := trPair_mono (CFC.posPart_nonneg H) hp'
  rwa [show trPair H⁺ 1 = H⁺.trace.re by rw [trPair,Matrix.mul_one]] at h

theorem excess_increment (hx : 0 ≤ X) (he : 0 ≤ E) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    excess X E r ≤ excess X E s ∧
    excess X E s ≤ excess X E r + (s-r) * E.trace.re := by
  have hh (t : ℝ) (ht : 0 ≤ t) :=
    (nonneg_iff_posSemidef.mp (smul_nonneg ht he)).isHermitian.sub
      (nonneg_iff_posSemidef.mp hx).isHermitian
  have hs := hr.trans h
  constructor
  · let P := activeCut (hh r hr).eigenvectorUnitary (hh r hr).eigenvalues
    have hp : 0 ≤ P ∧ P ≤ 1 := active_effect _ _
    unfold excess
    rw [← active_exact (hermitian_frame (hh r hr))]
    exact (trPair_mono hp.1 (sub_le_sub (smul_le_smul_of_nonneg_right h he) le_rfl)).trans
      (minorant hp.1 hp.2 (hh s hs))
  · let P := activeCut (hh s hs).eigenvectorUnitary (hh s hs).eigenvalues
    have hp : 0 ≤ P ∧ P ≤ 1 := active_effect _ _
    have ha : s • E-X = (r • E-X) + (s-r) • E := by rw [sub_smul]; abel
    have hb : trPair P E ≤ E.trace.re := by
      rw [trPair_comm]
      simpa only [trPair,Matrix.mul_one] using trPair_mono he hp.2
    unfold excess
    rw [← active_exact (hermitian_frame (hh s hs))]
    change trPair P _ ≤ _
    rw [ha,trPair_add,trPair_smul]
    exact add_le_add (minorant hp.1 hp.2 (hh r hr)) (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h))

end StrongAdditivity.IntegralProbe
