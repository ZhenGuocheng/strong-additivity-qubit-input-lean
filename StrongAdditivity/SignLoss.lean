import StrongAdditivity.SignAverage
import StrongAdditivity.PaddedGram

/-! # Integrating the binary entropy loss -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (m : Matching I) (i : I) (Y : I → CMatrix A) (t l : Segment)

theorem sign_gain :
    (signMap l m i t).value Y =
      g ((signedBlock l (scaledPair (Y i) (Y (m.mate i)) t))ᴴ *
        signedBlock l (scaledPair (Y i) (Y (m.mate i)) t)) -
      ∑ j, charges i (m.mate i) 1 t j * G (Y j) := by
  change blockGain (signCoeffs m i t l) (charges i (m.mate i) 1 t) Y = _
  rw [blockGain,sign_form m i Y t l,← G_adj (signedBlock _ _),G,conjTranspose_conjTranspose]

theorem sign_loss (hl : 0 < l.val) :
    0 ≤ (penaltyMap m i t).value Y - (signMap l m i t).value Y ∧
    (penaltyMap m i t).value Y - (signMap l m i t).value Y ≤
      17 * fineWeight l * tupleMass Y := by
  let X := scaledPair (Y i) (Y (m.mate i)) t
  let V := signedBlock 0 X
  have hp := (posSemidef_conjTranspose_mul_self V).nonneg
  have ht : (Vᴴ*V).trace.re ≤ tupleMass Y := by
    have he := (signMap origin m i t).combined_mass_le Y
    change hsSq (combine (signCoeffs m i t 0) Y) ≤ _ at he
    rw [show (0:ℝ) = origin.val from rfl,sign_form m i Y t origin] at he
    rw [Matrix.trace_mul_comm]
    exact he
  have hn := (nonneg_iff_posSemidef.mp hp).trace_nonneg.1
  rw [← sign_origin,sign_gain,sign_gain,sub_sub_sub_cancel_right,signed_mixture l.property]
  obtain ⟨h₁,h₂⟩ := sign_entropy hp hl.le l.property.2
  exact ⟨h₁,h₂.trans (mul_le_mul (binary_fine hl l.property.2) ht hn
    (mul_nonneg (by norm_num) (fine_pos hl).le))⟩

variable {p : ℝ}

theorem ordered_loss (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ value (ordered p (penaltyMap m i)) Y -
      value (ordered p (signMap (smoothLevel p) m i)) Y ∧
    value (ordered p (penaltyMap m i)) Y -
      value (ordered p (signMap (smoothLevel p) m i)) Y ≤ 1088 * tupleMass Y * p^118 := by
  let r := smoothLevel p
  have hl : 0 < r.val := (level_eq hp hp').symm ▸ cutoff_pos hp
  have h := density_integrable hp hp'
  have hi := value_integrable (joint_penalty m i) h continuous_clip Y
  have hj := value_integrable (joint_sign r m i) h continuous_clip Y
  unfold value ordered integrate
  rw [← integral_sub hi hj]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    rw [← mul_sub]
    exact mul_nonneg (density_pos ((cutoff_pos hp).trans ht.1)).le
      (sign_loss m i Y (clip t) r hl).1
  apply le_trans (b := ∫ t in Ioc (cutoff p) 1, density t * (17*fineWeight r*tupleMass Y))
  · apply setIntegral_mono_on (hi.sub hj) (h.mul_const _) measurableSet_Ioc
    intro t ht
    change density t * _ - density t * _ ≤ _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sign_loss m i Y (clip t) r hl).2
      (density_pos ((cutoff_pos hp).trans ht.1)).le
  rw [integral_mul_const,density_mass hp hp',show r.val = cutoff p from level_eq hp hp',
    fine_cutoff hp]
  have hm := tupleMass_nonneg Y
  have he : 64 * (p^2)⁻¹ * (17 * p^120 * tupleMass Y) = 1088 * tupleMass Y * p^118 := by
    field_simp
    ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end StrongAdditivity.IntegralProbe
