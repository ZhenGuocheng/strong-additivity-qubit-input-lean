import StrongAdditivity.FlatGain
import StrongAdditivity.ProbeIntegral

/-! # Taking the two-sign inequality through the probe measure -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {f g : (I → CMatrix A) → ℝ} {a b : ℝ}
omit [Fintype I] [DecidableEq A] in
theorem Mean.add (hf : Mean Y i W f a) (hg : Mean Y i W g b) :
    Mean Y i W (fun Z => f Z + g Z) (a+b) := by
  intro t
  linarith only [hf t,hg t]

omit [Fintype I] [DecidableEq A] in
theorem Mean.smul (hf : Mean Y i W f a) (hb : 0 ≤ b) :
    Mean Y i W (fun Z => b * f Z) (b*a) := by
  intro t
  linarith only [mul_le_mul_of_nonneg_left (hf t) hb]

omit [Fintype I] [DecidableEq A] in
theorem Mean.sum {J : Type} {s : Finset J} {F : J → (I → CMatrix A) → ℝ}
    (h : ∀ j ∈ s, Mean Y i W (F j) b) :
    Mean Y i W (fun Z => ∑ j ∈ s, F j Z) (s.card*b) := by
  intro t
  have hl := Finset.sum_le_sum (s := s) fun j hj => h j hj t
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div,
    Finset.sum_add_distrib] at hl
  linarith

omit [Fintype I] [DecidableEq A] in
theorem Mean.lower (hf : Mean Y i W f a) :
    LowerCurve (fun t => f (shiftOne Y i W t)) (a * hsSq W) := by
  intro c hc
  refine Eventually.of_forall fun t => ?_
  have h₀ : shiftOne Y i W 0 = Y := by simp [shiftOne]
  simp only [h₀]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc.le (sq_nonneg t))).trans (hf t)

theorem mean_probe {S : Parameter → GainMap I} (hs : Joint S)
    (h : ∀ z, Mean Y i W (S z).value b) : Mean Y i W (value (probeAverage S)) b := by
  intro t
  let V := fun (Z : I → CMatrix A) (p : ℝ × ℝ) =>
    probeDensity p * (S (coordinates p)).value Z
  have hi (Z : I → CMatrix A) : Integrable (V Z) parameterMeasure :=
    value_integrable hs probe_integrable continuous_coordinates Z
  let X := shiftOne Y i W t
  let Z := shiftOne Y i W (-t)
  let c := t^2*(b * hsSq W)
  have hu : (∫ p, V Y p + probeDensity p * c ∂parameterMeasure) ≤
      ∫ p, (V X p + V Z p)/2 ∂parameterMeasure := by
    apply integral_mono ((hi Y).add (probe_integrable.mul_const _)) (((hi X).add (hi Z)).div_const _)
    intro p
    dsimp only [V,X,Z,c,Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (h (coordinates p) t)
      (show 0 ≤ probeDensity p from (Real.exp_pos _).le)]
  rw [integral_add (hi Y) (probe_integrable.mul_const _),integral_mul_const,probe_mass,one_mul,
    integral_div,integral_add (hi X) (hi Z)] at hu
  exact hu

end StrongAdditivity.IntegralProbe
