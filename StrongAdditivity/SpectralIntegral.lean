import StrongAdditivity.LinkBracket
import StrongAdditivity.LinkMultiplier

/-! # Integration of a translated mixed spectral multiplier in Hilbert–Schmidt norm -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Regulation.Samples Set
open scoped Matrix.Norms.Frobenius
namespace HSIntegration

/-- The Bochner integral and the norm bound below use the same Frobenius norm. -/
scoped instance (priority := high) hsContinuousENorm {A : Type} [Fintype A] :
    ContinuousENorm (CMatrix A) := SeminormedAddGroup.toContinuousENorm

scoped instance (priority := high) hsENormedAddMonoid {A : Type} [Fintype A] :
    ENormedAddMonoid (CMatrix A) := NormedAddGroup.toENormedAddMonoid

end HSIntegration

open scoped HSIntegration

variable {A : Type} [Fintype A] [DecidableEq A] {x y V T S : CMatrix A}
    {m : LinkKind} {D t b : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}

def spectralShift (x y V : CMatrix A) (f : ℝ → ℝ) (c : ℝ) :=
  mixedKernel x y V (fun z => (f (c+z) : ℂ))

def spectralIntegral (x y V : CMatrix A) (f : ℝ → ℝ) (w : ℝ → ℂ) :=
  ∫ c, w c • spectralShift x y V f c

theorem shift_cont (hf : Continuous f) (x y V : CMatrix A) :
    Continuous (spectralShift x y V f) := by
  unfold spectralShift mixedKernel
  refine (continuous_const.matrix_mul (continuous_matrix fun i j => ?_)).matrix_mul continuous_const
  simp only [Matrix.of_apply]
  exact (Complex.continuous_ofReal.comp (hf.comp (continuous_id.add continuous_const))).mul
    continuous_const

theorem spectral_support (hf : Continuous f) (hw : Continuous w) (hc : HasCompactSupport w)
    (x y V : CMatrix A) : Integrable (fun c => w c • spectralShift x y V f c) :=
  (hw.smul (shift_cont hf _ _ _)).integrable_of_hasCompactSupport hc.smul_right

def linkEntry (x y : CMatrix A) (a d : A) : CMatrix A →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => between (eigU x) (eigU y) Z a d
      map_add' := by intros; simp [between,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp [between] }

theorem spectral_entry (hi : Integrable (fun c => w c • spectralShift x y V f c)) (a d : A) :
    between (eigU x) (eigU y) (spectralIntegral x y V f w) a d =
      (∫ c, w c * (f (c+logGap x y a d) : ℂ)) * between (eigU x) (eigU y) V a d := by
  change linkEntry x y a d (∫ c, w c • spectralShift x y V f c) = _
  refine ((linkEntry x y a d).integral_comp_comm hi).symm.trans ?_
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with c
  refine ((linkEntry x y a d).map_smul (w c) (spectralShift x y V f c)).trans ?_
  change w c * between (eigU x) (eigU y) (spectralShift x y V f c) a d = _
  rw [spectralShift,mult_entry,mul_assoc]

def applyBracket (T S R : CMatrix A) : CMatrix A →L[ℂ] CMatrix A :=
  LinearMap.toContinuousLinearMap
    { toFun := linkBracket T S R
      map_add' := by
        intros
        simp only [linkBracket,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul]
        abel
      map_smul' := by
        intros
        simp only [linkBracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,RingHom.id_apply] }

theorem bracket_integral (hi : Integrable (fun c => w c • spectralShift x y V f c))
    (T S R : CMatrix A) :
    linkBracket T S R (spectralIntegral x y V f w) =
      ∫ c, w c • linkBracket T S R (spectralShift x y V f c) := by
  change applyBracket T S R (∫ c, w c • spectralShift x y V f c) = _
  refine ((applyBracket T S R).integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with c
  exact (applyBracket T S R).map_smul (w c) (spectralShift x y V f c)

end StrongAdditivity.IntegralProbe
