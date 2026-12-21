import StrongAdditivity.GramCurve
import StrongAdditivity.SecondTest

/-! # Comparing two curves through a phase maximum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- At the common point the phase path has velocity `i` times the amplitude
velocity, and the two paths have identical acceleration. The second derivatives
of their Gram matrices therefore agree. -/
theorem compare_curves {ε : ℝ} (hε : 0 < ε) {X G Z V : ℝ → Matrix A B ℂ}
    {H : Matrix A B ℂ} {t : ℝ} (hX : HasDerivAt X (G t) t) (hG : HasDerivAt G H t)
    (hZ : ∀ s, HasDerivAt Z (V s) s) (hV : HasDerivAt V H 0)
    (h0 : Z 0 = X t) (h1 : V 0 = Complex.I • G t)
    (hm : ∀ s, regG ε (Z s) ≤ regG ε (Z 0)) :
    ∃ c : ℝ, HasDerivAt (fun s => regSpeed ε (X s) (G s)) c t ∧ c ≤ 4 * hsSq (G t) := by
  have hp := regGram_positive hε (X t)
  have hs := hermitian_frame hp.isHermitian
  have ht := deriv_regSpeed hε hX hG hs hp.eigenvalues_pos
  have hs' : inFrame hp.isHermitian.eigenvectorUnitary (regGram ε (Z 0)) =
      realDiag hp.isHermitian.eigenvalues := by rw [h0]; exact hs
  have hv := deriv_regSpeed hε (hZ 0) hV hs' hp.eigenvalues_pos
  have hn := second_nonpos (fun s => deriv_regG hε (hZ s)) hv hm
  rw [h0, h1, gramAccel_imag] at hn
  refine ⟨_, ht, ?_⟩
  apply le_trans _ (gram_hessian_le (X t) (G t) hε.le hs hp.eigenvalues_pos)
  linarith only [hn]

end StrongAdditivity
