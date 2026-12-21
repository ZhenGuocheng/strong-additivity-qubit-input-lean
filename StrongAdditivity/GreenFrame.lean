import StrongAdditivity.SpectralCut
import StrongAdditivity.ParallelSum

/-! # Resolvents compressed to an interval in the spectrum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {U : BasisU A} {d : A → ℝ} {X : CMatrix A}

theorem green_frame (hx : 0 ≤ X) (he : inFrame U X = realDiag d) {z : ℝ} (hz : 0 < z) :
    inFrame U (green X z) = realDiag (fun i => (d i + z)⁻¹) := by
  have hd (i : A) : 0 < d i + z :=
    add_pos_of_nonneg_of_pos ((expectation_diag U i he) ▸ expectation_nonneg U i hx) hz
  apply frame_inverse (shifted_pd hx hz) _ hd
  rw [inFrame_add, he, inFrame_smul, inFrame_one]
  ext i j
  by_cases h : i = j <;> simp [h, realDiag, Complex.real_smul]

theorem cut_green_lower (hx : 0 ≤ X) (he : inFrame U X = realDiag d)
    {s : Finset A} {l z : ℝ} (_hl : 0 < l) (hs : ∀ i ∈ s, d i ≤ 2*l)
    (hz : 0 < z) (hz' : z ≤ 2*l) :
    (4*l)⁻¹ • cut U s ≤ green X z := by
  rw [← inFrame_mono_iff U, inFrame_smul, frame_cut, realDiag_smul, green_frame hx he hz]
  apply realDiag_mono
  intro i
  have hi : 0 ≤ d i := (expectation_diag U i he) ▸ expectation_nonneg U i hx
  split
  next hh =>
    rw [mul_one]
    exact inv_anti₀ (by positivity) (by linarith [hs i hh])
  next => rw [mul_zero]; positivity

theorem cut_green_square (hx : 0 ≤ X) (he : inFrame U X = realDiag d)
    {s : Finset A} {l z : ℝ} (hl : 0 < l) (hs : ∀ i ∈ s, l ≤ d i + z)
    (hz : 0 < z) :
    green X z * cut U s * green X z ≤ (l⁻¹)^2 • cut U s := by
  rw [← inFrame_mono_iff U, inFrame_mul, inFrame_mul, inFrame_smul, frame_cut,
    green_frame hx he hz, realDiag_mul, realDiag_mul, realDiag_smul]
  apply realDiag_mono
  intro i
  split
  next hi =>
    rw [mul_one, mul_one, ← sq]
    have hb : l ≤ d i + z := hs i hi
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hl.le.trans hb)) (inv_anti₀ hl hb) _
  next => simp

theorem cut_green_comm (hx : 0 ≤ X) (he : inFrame U X = realDiag d)
    (s : Finset A) {z : ℝ} (hz : 0 < z) :
    cut U s * green X z = green X z * cut U s :=
  cut_comm U s (green_frame hx he hz)

end StrongAdditivity
