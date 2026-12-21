import StrongAdditivity.LogPairing

/-! # The entropy Hessian decreases in the positive matrix order -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def logForm (X D : CMatrix A) : ℝ :=
  open Classical in
  if h : X.PosDef then gHessian h.isHermitian.eigenvectorUnitary h.isHermitian.eigenvalues D else 0

def sandwich (D R S : CMatrix A) := trPair Dᴴ (R * D * S)

theorem avg_sandwich {X : CMatrix A} (hx : X.PosDef) (D : CMatrix A) :
    Averages (fun t => sandwich D (logRes X t) (logRes X t)) (logForm X D) := by
  rw [logForm, dite_eq_left hx]
  exact avg_log_form (hermitian_frame hx.isHermitian) hx.eigenvalues_pos _

omit [DecidableEq A] in
theorem sandwich_left (D R S : CMatrix A) : sandwich D R S = trPair (Dᴴ * R * D) S := by
  simp only [sandwich, trPair, Matrix.mul_assoc]

omit [DecidableEq A] in
theorem sandwich_right (D R S : CMatrix A) : sandwich D R S = trPair (D * S * Dᴴ) R := by
  rw [sandwich_left, trPair, trPair, Matrix.mul_assoc _ D S, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem sandwich_mono {R T S U : CMatrix A} (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hrt : R ≤ T) (hsu : S ≤ U) (D : CMatrix A) :
    sandwich D R S ≤ sandwich D T U := by
  calc
    _ ≤ sandwich D T S := by
      rw [sandwich_right, sandwich_right]
      exact trPair_mono ((nonneg_iff_posSemidef.mp hs).mul_mul_conjTranspose_same D).nonneg hrt
    _ ≤ _ := by
      rw [sandwich_left, sandwich_left]
      exact trPair_mono
        ((nonneg_iff_posSemidef.mp (hr.trans hrt)).conjTranspose_mul_mul_same D).nonneg hsu

theorem logForm_nonneg {X : CMatrix A} (hx : X.PosDef) (D : CMatrix A) : 0 ≤ logForm X D := by
  refine (Averages.const 0).mono (avg_sandwich hx D) fun t ht => ?_
  rw [sandwich_left]
  have h := (logRes_pd hx ht).posSemidef
  exact trPair_nonneg (h.conjTranspose_mul_mul_same _).nonneg h.nonneg

theorem logForm_antitone {X Y : CMatrix A} (hx : X.PosDef) (hy : Y.PosDef) (h : X ≤ Y)
    (D : CMatrix A) : logForm Y D ≤ logForm X D := by
  refine (avg_sandwich hy D).mono (avg_sandwich hx D) fun t ht => ?_
  have hr := (logRes_pd hy ht).posSemidef.nonneg
  have he := logRes_antitone hx hy h ht
  exact sandwich_mono hr hr he he D

theorem logForm_frame {X : CMatrix A} (hx : X.PosDef) {U : BasisU A} {d : A → ℝ}
    (he : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) (D : CMatrix A) :
    logForm X D = gHessian U d D := by
  rw [← (avg_sandwich hx D).value]
  exact (avg_log_form he hd D).value

end StrongAdditivity
