import StrongAdditivity.KernelAverage

/-! # Dimension-independent displacement bounds under positive integration -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def Change (F : Average I) (Y W : I → CMatrix A) (b : ℝ) : Prop :=
  |value F W - value F Y| ≤ mass F * b

namespace Change
variable {F H : Average I} {Y W : I → CMatrix A} {b r : ℝ}

theorem add (hf : Change F Y W b) (hh : Change H Y W b) :
    Change (fun f => F f + H f) Y W b := by
  unfold Change at *
  change |value F W + value H W - (value F Y + value H Y)| ≤ (mass F + mass H)*b
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hf hh)

theorem smul (hf : Change F Y W b) (hr : 0 ≤ r) :
    Change (fun f => r * F f) Y W b := by
  change |r * value F W - r * value F Y| ≤ r * mass F * b
  rw [← mul_sub,abs_mul,abs_of_nonneg hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left hf hr

theorem sum {L : Type} (s : Finset L) (P : L → Average I) (hp : ∀ i, Change (P i) Y W b) :
    Change (fun f => ∑ i ∈ s, P i f) Y W b := by
  change |∑ i ∈ s, value (P i) W - ∑ i ∈ s, value (P i) Y| ≤ (∑ i ∈ s, mass (P i)) * b
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hp i)

theorem point [Nonempty I] {S : GainMap I} (hs : S.factor ≤ r)
    (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2) (hw : tupleMass (W-Y) ≤ 1) :
    Change (fun f => f S) Y W (8*r*√(tupleMass (W-Y))) := by
  have ha := nonempty_of_mass hy
  have ht := blockGain_bound S.orthogonal S.bounded Y (W-Y)
  rw [add_sub_cancel] at ht
  have hu : √(tupleMass Y + tupleMass (W-Y) + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  change |S.value W - S.value Y| ≤ 1 * _
  rw [one_mul]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have he := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (holderFactor_nonneg I S.B))
  unfold GainMap.factor at hs
  linarith only [he,hs]

variable {U X : Type} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {weight : X → ℝ} {param : X → U} {S : U → GainMap I}

theorem integral (hs : Joint S) (hw : Integrable weight μ) (hp : Continuous param)
    (hn : ∀ᵐ x ∂μ, 0 ≤ weight x) (he : ∀ t, Change (fun f => f (S t)) Y W b) :
    Change (integrate μ weight param S) Y W b := by
  have hi := value_integrable hs hw hp W
  have hj := value_integrable hs hw hp Y
  simp only [Change,value,integrate,mass,mul_one,← integral_sub hi hj,← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hi.sub hj).abs (hw.mul_const b)
  filter_upwards [hn] with x hx
  rw [Pi.sub_apply,← mul_sub,abs_mul,abs_of_nonneg hx]
  apply mul_le_mul_of_nonneg_left _ hx
  have ht : |(S (param x)).value W - (S (param x)).value Y| ≤ 1*b := he _
  rwa [one_mul] at ht

end Change

end StrongAdditivity.IntegralProbe
