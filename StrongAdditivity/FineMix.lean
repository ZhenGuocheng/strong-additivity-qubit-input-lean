import StrongAdditivity.SharpWeight
import StrongAdditivity.ProbePinching

/-! # Binary entropy loss for the cutoff and the sign mixture -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X E : CMatrix A} {t : ℝ}

theorem fine_mix (hx : 0 ≤ X) (he : 0 ≤ E) (ht : 0 < t) (ht' : t ≤ 1) :
    mixGain X (t • E) ≤ 17*fineWeight t * (X.trace.re + E.trace.re) := by
  have hx' : 0 ≤ X.trace.re := (nonneg_iff_posSemidef.mp hx).trace_nonneg.1
  have he' : 0 ≤ E.trace.re := (nonneg_iff_posSemidef.mp he).trace_nonneg.1
  have hf := le_fine ht ht'
  have hl : Real.log (1+t) ≤ 17*fineWeight t := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+t)]
  have hm : t * (Real.log (1+t) - Real.log t) ≤ 17*fineWeight t := by
    have hh : Real.log (1+t) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+t)]
    linarith only [mul_le_mul_of_nonneg_left hh ht.le,log_tail ht,hf]
  rw [mixGain,g_scale (nonneg_iff_posSemidef.mp he).isHermitian,phi]
  linarith only [g_average hx he ht, mul_le_mul_of_nonneg_right hl hx',
    mul_le_mul_of_nonneg_right hm he']

theorem binary_fine (ht : 0 < t) (ht' : t ≤ 1) :
    -phi (1-t)-phi t ≤ 17*fineWeight t := by
  have h : -phi (1-t) ≤ t := by
    rcases ht'.eq_or_lt with h|h
    · rw [h,sub_self,phi_zero]
      norm_num
    have hp : 0 < 1-t := sub_pos.mpr h
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [Real.log_inv,mul_sub (1-t) (1-t)⁻¹,mul_inv_cancel₀ hp.ne'] at hh
    rw [phi]
    linarith
  rw [show phi t = t * Real.log t from rfl]
  linarith only [h,log_tail ht,le_fine ht ht']

def signMean (X : CMatrix (Bool × A)) (t : ℝ) :=
  (1-t) • X + t • (flipSign A * X * (flipSign A)ᴴ)

theorem sign_entropy {X : CMatrix (Bool × A)} (hx : 0 ≤ X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ g X - g (signMean X t) ∧
    g X - g (signMean X t) ≤ (-phi (1-t)-phi t) * X.trace.re := by
  let S := flipSign A
  let V : ReferenceIsometry (Bool × A) (Bool × A) :=
    ⟨S,by rw [show S = flipSign A by rfl,flip_herm,flip_sq]⟩
  have hg : g (S*X*Sᴴ) = g X := g_congruent hx V
  have hr : (S*X*Sᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,show Sᴴ*S = 1 from V.isometry,Matrix.one_mul]
  have hh := conj_mono' hx S
  rw [Matrix.mul_zero,Matrix.zero_mul] at hh
  have hl := sub_nonneg.mpr ht'
  have hm := g_convex hx hh hl ht (sub_add_cancel 1 t) (show signMean X t = _ from rfl)
  rw [hg] at hm
  have hn := mixGain_nonneg (smul_nonneg hl hx) (smul_nonneg ht hh)
  unfold mixGain at hn
  rw [g_scale (nonneg_iff_posSemidef.mp hx).isHermitian,
    g_scale (nonneg_iff_posSemidef.mp hh).isHermitian,hg,hr] at hn
  change 0 ≤ g (signMean X t) - _ - _ at hn
  constructor <;> linarith only [hm,hn]

end StrongAdditivity.IntegralProbe
