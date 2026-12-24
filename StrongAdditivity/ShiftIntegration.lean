import StrongAdditivity.SignedPolynomial

/-! # The translated kernel integrated against the signed measure -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {F : Average I} {Y D T : I → CMatrix A}
    {C : CMatrix I} {p r l m b : ℝ}

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F) (hl : LogBounds P Y l m)

theorem kernel_integral (hr : 0 ≤ fullWindow p) :
    (∫ᵛ z, kernelIntegral (fullWindow p) z ∂<•(h.omega hf)) =
      integralOmega F Y D (kernelIntegral (fullWindow p)) :=
  h.omega_integral hf (continuous_kernelIntegral _) (c := 24*Real.exp (-(fullWindow p/4)) +
    (4+2*|fullWindow p|+|fullOffset (fullWindow p)|)) (by positivity) (kernel_envelope hr)

include hl

theorem shift_profile {t : ℝ} (ht : |t| ≤ fullWindow p) :
    (∫ᵛ z, shiftKernel (z-t) ∂<•(h.omega hf)) =
      rightPair F Y D - F (fun S => S.profile Y D t) := by
  rw [h.omega_integral hf (f := fun z => shiftKernel (z-t)) (continuous_shiftKernel.comp (continuous_id.sub continuous_const))
    (c := 4+|t|) (by positivity) (shift_le_half t)]
  exact h.kernel_separation hf hl ht

/-- Integration over the relative scale commutes with the signed spectral
integral. The identity for the averaged profile supplies integrability. -/
theorem integrated_shifts (he : Exact F) :
    let R := fullWindow p
    let g := fun t => ∫ᵛ z, shiftKernel (z-t) ∂<•(h.omega hf)
    IntervalIntegrable g volume (-R) R ∧
      (∫ t in (-R)..R, g t) = ∫ᵛ z, kernelIntegral R z ∂<•(h.omega hf) := by
  let R := fullWindow p
  let g := fun t => ∫ᵛ z, shiftKernel (z-t) ∂<•(h.omega hf)
  have hr : 0 ≤ R := fullWindow_nonneg h.pos h.small
  obtain ⟨hi,hu⟩ := h.expansion.integrate_profile hf he hr
  have hg : Set.EqOn g (fun t => rightPair F Y D - F (fun S => S.profile Y D t))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun _ ht => h.shift_profile hf hl (abs_le.mpr ht)
  have ht := (intervalIntegrable_const (c := rightPair F Y D)).sub hi
  refine ⟨?_,?_⟩
  · exact (intervalIntegrable_congr (hg.mono Set.uIoc_subset_uIcc)).mpr ht
  · change (∫ t in (-R)..R, g t) = ∫ᵛ z, kernelIntegral R z ∂<•(h.omega hf)
    rw [intervalIntegral.integral_congr hg,
      intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
      smul_eq_mul,sub_neg_eq_add,← two_mul,← hu]
    exact (h.kernel_integral hf hr).trans (h.kernel_identity hl hf) |>.symm

theorem signed_shift_lower (he : Exact F) (hd : Dominated F C) (hb : 0 ≤ b)
    (hg : (blockCost C Y).re - value F Y ≤ b*p^112) :
    2 * fullWindow p * (-secondError p r b (IntegralProbe.mass F) - pairingError F C Y D) ≤
      ∫ᵛ z, kernelIntegral (fullWindow p) z ∂<•(h.omega hf) := by
  let R := fullWindow p
  let e := -secondError p r b (IntegralProbe.mass F) - pairingError F C Y D
  have hr : 0 ≤ R := fullWindow_nonneg h.pos h.small
  obtain ⟨hi,hu⟩ := h.integrated_shifts hf hl he
  rw [← hu]
  have he' : 2 * fullWindow p * e = (∫ _ : ℝ in (-R)..R, e) := by
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,R]
  rw [he']
  apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi
  exact fun _ ht => h.shift_integral hf hl hd hb hg (abs_le.mpr ht)

end Directions

end StrongAdditivity.IntegralProbe
