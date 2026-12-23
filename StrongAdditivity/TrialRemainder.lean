import StrongAdditivity.TrialDeterminant
import StrongAdditivity.LogDetError
import StrongAdditivity.ResolventProfile
import StrongAdditivity.ResolventFourth

/-! # Integration of the fourth-order bound in the trial entropy -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

def remainder (d : A → ℝ) (Z : CMatrix A) (b h z : ℝ) :=
  Six.matrixKernel (gram d Z b h) z - Six.matrixKernel (gram d Z b 0) z -
    h^2 * profile d Z b z

theorem remainder_eq (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    remainder d Z b h z =
      loss (resolvent d Z b z * (resolvent d Z b z)ᴴ) (h^2) := by
  have ht := gram_change d Z b h
  have he := trial_log d Z b h hz
  rw [remainder,profile_eq d Z b hz,Six.matrixKernel,Six.matrixKernel,loss,← he,
    show (gram d Z b h).trace.re = h^2 * hsSq Z + (gram d Z b 0).trace.re from
      (sub_eq_iff_eq_add.mp ht)]
  unfold hsSq
  ring

theorem remainder_bound (hg : Zᴴ*Z ≤ r • (realDiag d * realDiag d)) (b h : ℝ) (hz : 0 < z) :
    0 ≤ remainder d Z b h z ∧
    remainder d Z b h z ≤ (h^4/2*r^2) * fourth d b z := by
  let J := resolvent d Z b z
  rw [remainder_eq d Z b h hz]
  have hh := matrix_log_error (posSemidef_self_mul_conjTranspose J).nonneg (sq_nonneg h)
  refine ⟨hh.1,hh.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (fourth_bound hg b hz)
    (show 0 ≤ (h^2)^2/2 by positivity)).trans_eq ?_
  unfold fourth
  ring

theorem remainder_integral (hd : ∀ i, 0 < d i) (Z : CMatrix A) (hb : 0 < b) (h : ℝ) :
    IntegrableOn (remainder d Z b h) (Ioi 0) ∧
    g (gram d Z b h) - g (gram d Z b 0) - h^2 * (hsSq Z + coefficient d Z b) =
      ∫ z in Ioi 0, remainder d Z b h z := by
  obtain ⟨hi,h₁⟩ := Six.logdet_integral (gram_pos d Z b h)
  obtain ⟨hj,h₂⟩ := Six.logdet_integral (gram_pos d Z b 0)
  obtain ⟨hk,h₃⟩ := integrate_profile hd Z hb
  have hh : IntegrableOn (fun z => Six.matrixKernel (gram d Z b h) z -
      Six.matrixKernel (gram d Z b 0) z) (Ioi 0) := hi.sub hj
  refine ⟨hh.sub (hk.const_mul _),?_⟩
  unfold remainder
  rw [integral_sub hh (hk.const_mul (h^2)),integral_sub hi hj,integral_const_mul,
    h₁,h₂,h₃]
  linarith only [gram_change d Z b h]

theorem integral_bound (hd : ∀ i, 0 < d i) (hg : Zᴴ*Z ≤ r • (realDiag d * realDiag d))
    (hb : 0 < b) (h : ℝ) :
    |g (gram d Z b h) - g (gram d Z b 0) - h^2 * (hsSq Z + coefficient d Z b)| ≤
      (h^4/2*r^2) * ((∑ j, (d j)^2)/b^2) := by
  obtain ⟨hi,h₁⟩ := remainder_integral hd Z hb h
  obtain ⟨hj,h₂⟩ := integrate_fourth hd hb
  have ha : ∀ᵐ z ∂volume.restrict (Ioi 0), 0 ≤ remainder d Z b h z ∧
      remainder d Z b h z ≤ (h^4/2*r^2) * fourth d b z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact remainder_bound hg b h hz
  rw [h₁,abs_of_nonneg (integral_nonneg_of_ae (ha.mono fun _ hh => hh.1)),← h₂,
    ← integral_const_mul]
  exact integral_mono_ae hi (hj.const_mul _) (ha.mono fun _ hh => hh.2)

end StrongAdditivity.Shear
