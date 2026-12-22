import StrongAdditivity.UncutFlow
import StrongAdditivity.WindowTails

/-! # Removing the cutoff from the weighted commutator and bounding the lost integral -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Frequency Regulation.Samples Set
open scoped Matrix.Norms.Frobenius HSIntegration
variable {A : Type} [Fintype A] [DecidableEq A] {x y V T S : CMatrix A}
    {m : LinkKind} {D t b : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
variable {p : ℝ}

theorem discarded_bound (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x)
    (hd : 1 ≤ D) (T S : CMatrix A) (t : ℝ) :
    linkError T S y (transform (outputKernel m) t • linkFlow x y (linkV m x y) t -
        cutoffFlow m x y D t) ≤
      fourierTailCost p x y T S * Real.exp ((1-D)/4) * 16 := by
  obtain ⟨he,hi⟩ := subtract_cutoff hx hy hp hg hh hd t
  rw [he,linkError,bracket_integral hi]
  have hj := (cutoff_mass D).1.const_mul (fourierTailCost p x y T S * Real.exp ((1-D)/4))
  rw [← (cutoff_mass D).2,← integral_const_mul]
  apply norm_integral_le_of_norm_le hj
  filter_upwards with c
  change HS (lostWeight D t c • linkBracket T S (leftRoot y)
    (spectralShift x y (linkV m x y) (outputKernel m) c)) ≤ _
  rw [HS_smul_complex]
  apply (mul_le_mul_of_nonneg_left (weighted_bracket hx hy hp hg hh T S c) (norm_nonneg _)).trans
  rw [mul_left_comm,mul_assoc (fourierTailCost _ _ _ _ _) (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (lostWeight_bound hd t c) (fourierTailCost_pos _ _ _ _ _)

theorem bracket_scale_complex (T S y Z : CMatrix A) (a : ℂ) :
    linkError T S y (a • Z) = ‖a‖ * linkError T S y Z := by
  simp only [linkError,linkBracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,HS_smul_complex]

theorem bracket_split (T S y Z W : CMatrix A) :
    linkError T S y Z ≤ linkError T S y W + linkError T S y (Z-W) := by
  unfold linkError
  rw [bracket_sub]
  linarith only [(le_abs_self _).trans (HS_abs (linkBracket T S (leftRoot y) Z)
    (linkBracket T S (leftRoot y) W))]

theorem transfer_bound (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x)
    (hd : 1 ≤ D) (T S : CMatrix A) {K : ℝ} (hk : ∀ c, ‖fourierWeight m D t c‖ ≤ K) :
    ‖transform (outputKernel m) t‖ * linkError T S y (linkFlow x y (linkV m x y) t) ≤
      K * windowInt D (derivativeError m x y T S) +
      fourierTailCost p x y T S * Real.exp ((1-D)/4) * 16 := by
  rw [← bracket_scale_complex]
  exact (bracket_split _ _ _ _ (cutoffFlow m x y D t)).trans
    (add_le_add (cutoff_bound hd m x y T S hk) (discarded_bound hx hy hp hg hh hd T S t))

end StrongAdditivity.IntegralProbe
