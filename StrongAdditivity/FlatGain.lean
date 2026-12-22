import StrongAdditivity.SupportedIncrement
import StrongAdditivity.PhaseTuple
import StrongAdditivity.GainMap

/-! # Symmetric changes at a single block, including singular blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}

theorem phi_floor {x : ℝ} (hx : 0 ≤ x) : -1 ≤ phi x := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [phi_zero]; norm_num
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at he
  unfold phi
  linarith

theorem G_floor {B : Type} [Fintype B] (M : Matrix A B ℂ) :
    -(Fintype.card A : ℝ) ≤ G M := by
  have hp := posSemidef_self_mul_conjTranspose M
  rw [G,g_spectral hp.isHermitian]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => phi_floor (hp.eigenvalues_nonneg i))

def shiftOne (Y : I → CMatrix A) (i : I) (W : CMatrix A) (t : ℝ) :=
  Y + t • (Pi.single i W : I → CMatrix A)

def Flat (Y : I → CMatrix A) (i : I) (W : CMatrix A) : Prop :=
  ∀ t : ℝ, (Y i + t • W) * (Y i + t • W)ᴴ = Y i * (Y i)ᴴ + t^2 • (W * Wᴴ)

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem flat_phase (Y : I → CMatrix A) (i : I) {P : CMatrix A} (hp : P.IsHermitian) :
    Flat Y i (phaseDir (Y i) P) := phase_left (Y i) hp

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem shift_at (Y : I → CMatrix A) (i : I) (W : CMatrix A) (t : ℝ) :
    shiftOne Y i W t i = Y i + t • W := by simp [shiftOne]

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem shift_away (Y : I → CMatrix A) (i : I) (W : CMatrix A) (t : ℝ) {j : I} (hj : j ≠ i) :
    shiftOne Y i W t j = Y j := by simp [shiftOne,Pi.single_eq_of_ne hj]

def Mean (Y : I → CMatrix A) (i : I) (W : CMatrix A) (f : (I → CMatrix A) → ℝ) (b : ℝ) :=
  ∀ t : ℝ, f Y + t^2*(b * hsSq W) ≤ (f (shiftOne Y i W t) + f (shiftOne Y i W (-t)))/2

omit [DecidableEq A] in
theorem Flat.mass (h : Flat Y i W) (t : ℝ) :
    tupleMass (shiftOne Y i W t) = tupleMass Y + t^2*hsSq W := by
  have he (X : I → CMatrix A) : tupleMass X = ∑ j, hsSq (X j) := by
    simp only [tupleMass_eq,HS_sq]
  rw [he,he,change_sum i (fun j => hsSq (Y j)) (fun j => hsSq (shiftOne Y i W t j))
    (fun j hj => by rw [shift_away Y i W t hj]),shift_at]
  simp only [hsSq,h t,Matrix.trace_add,Complex.add_re,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul]
  ring

theorem Flat.gain (h : Flat Y i W) (S : GainMap I) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hl : (S.K i * (S.K i)ᴴ) ⊗ₖ (a • (Y i * (Y i)ᴴ)) ≤ combine S.K Y * (combine S.K Y)ᴴ) :
    Mean Y i W S.value (Real.log a - Fintype.card S.B) := by
  intro t
  have hm := full_mean W t ha ha' hl
  have hb : Real.log a - Fintype.card S.B ≤ G (S.K i) + hsSq (S.K i) * Real.log a := by
    rw [S.orthogonal.weight]
    linarith only [G_floor (S.K i),mul_le_mul_of_nonpos_right (S.bounded i) (Real.log_nonpos ha.le ha')]
  have hc (s : ℝ) : combine S.K (shiftOne Y i W s) =
      combine S.K Y + s • (S.K i ⊗ₖ W) := by
    rw [shiftOne,combine_add,combine_smul,combine_single]
    rfl
  have he (s : ℝ) : ∑ j, S.q j * G (shiftOne Y i W s j) = (∑ j, S.q j * G (Y j)) +
      S.q i * (g (Y i * (Y i)ᴴ + s^2 • (W * Wᴴ))-G (Y i)) := by
    rw [change_sum i (fun j => S.q j * G (Y j)) (fun j => S.q j * G (shiftOne Y i W s j))
      (fun j hj => by rw [shift_away Y i W s hj]),shift_at,mul_sub]
    simp only [G,h s]
  rw [S.orthogonal.weight] at hm hb
  simp only [GainMap.value,blockGain,hc,he,neg_sq]
  linarith only [hm,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (hsSq_nonneg W)) (sq_nonneg t)]

end StrongAdditivity.IntegralProbe
