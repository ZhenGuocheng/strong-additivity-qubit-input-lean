import StrongAdditivity.TraceOrder
import StrongAdditivity.LogIntegral

/-! # The positive resolvent on the unit interval -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

def logBlend (X : CMatrix A) (t : ℝ) : CMatrix A := (1 - t) • (1 : CMatrix A) + t • X

def logRes (X : CMatrix A) (t : ℝ) : CMatrix A := (logBlend X t)⁻¹

omit [Fintype A] in
theorem logBlend_pd {X : CMatrix A} (hx : X.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (logBlend X t).PosDef := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, logBlend, zero_smul, sub_zero, add_zero, one_smul]
    exact PosDef.one
  exact PosDef.posSemidef_add (PosSemidef.one.smul (sub_nonneg.mpr ht.2)) (hx.smul h)

theorem logRes_pd {X : CMatrix A} (hx : X.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (logRes X t).PosDef := (logBlend_pd hx ht).inv

theorem logRes_antitone {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef)
    (h : X ≤ Y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    logRes Y t ≤ logRes X t :=
  pd_inv_antitone (logBlend_pd hx ht) (logBlend_pd hy ht)
    (add_le_add le_rfl (smul_le_smul_of_nonneg_left h ht.1))

theorem frame_logBlend {U : BasisU A} {d : A → ℝ} {X : CMatrix A}
    (he : inFrame U X = realDiag d) (t : ℝ) :
    inFrame U (logBlend X t) = realDiag (fun i => logLine (d i) t) := by
  rw [logBlend, inFrame_add, inFrame_smul, inFrame_one, inFrame_smul, he]
  ext i j
  by_cases hij : i = j
  · simp [hij, realDiag, Complex.real_smul, logLine]
    ring
  · simp [hij, realDiag]

theorem frame_logRes {U : BasisU A} {d : A → ℝ} {X : CMatrix A}
    (he : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    inFrame U (logRes X t) = realDiag (fun i => (logLine (d i) t)⁻¹) := by
  let R := realDiag (fun i => (logLine (d i) t)⁻¹)
  have h : outFrame U R * logBlend X t = 1 := by
    apply Function.LeftInverse.injective (out_in_frame U)
    rw [inFrame_mul, in_out_frame, frame_logBlend he, inFrame_one]
    exact realDiag_inv _ fun i => logLine_pos (hd i) ht
  rw [logRes, Matrix.inv_eq_left_inv h, in_out_frame]

end StrongAdditivity
