import StrongAdditivity.SixArray
import StrongAdditivity.Amplitude

/-! # The six phases with velocities determined by a probability variation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Matrix.Norms.L2Operator

def phasePoint (p : Law Slot) (r : Slot → ℝ) (t : ℝ) : PureVector Slot where
  amp i := rotateAmp ((signedRoot p).amp i) (ampRate (p i) (r i)) t
  trace_rankOne_eq_one := by
    rw [trace_ket_real, mass_normSq]
    simp only [rotate_norm, ← mass_normSq, mass_ket, Complex.ofReal_one]

def phaseCurve (p : Law Slot) (r : Slot → ℝ) (t : ℝ) := sixArray (phasePoint p r t).amp

def phaseSpeed (p : Law Slot) (r : Slot → ℝ) (t : ℝ) :=
  sixArray (fun i => rotateSpeed ((signedRoot p).amp i) (ampRate (p i) (r i)) t)

def radialSpeed (p r : Slot → ℝ) :=
  sixArray (fun i => orientation i.2 * (ampSpeed (p i) (r i) : ℂ))

def radialAccel (p r : Slot → ℝ) :=
  sixArray (fun i => orientation i.2 * (ampAccel (p i) (r i) : ℂ))

variable (p : Law Slot) (r : Slot → ℝ)

theorem phasePoint_diag (t : ℝ) : diagProb (phasePoint p r t).state = p := by
  apply Subtype.ext
  funext i
  change diagProb (phasePoint p r t).state i = p i
  rw [diag_ket, phasePoint, rotate_norm, ← diag_ket, signedRoot_diag]

theorem phaseCurve_zero : phaseCurve p r 0 = sixArray (signedRoot p).amp := by
  simp [phaseCurve, phasePoint]

theorem phaseSpeed_zero : phaseSpeed p r 0 = Complex.I • radialSpeed p.weight r := by
  rw [phaseSpeed, radialSpeed, ← sixArray_smul]
  apply congrArg sixArray
  funext i
  rw [signedRoot_amp, rotate_speed_zero]
  rfl

theorem phaseCurve_deriv (t : ℝ) : HasDerivAt (phaseCurve p r) (phaseSpeed p r t) t := by
  unfold phaseCurve phaseSpeed
  exact deriv_six (f := fun s => (phasePoint p r s).amp) fun i => rotate_deriv _ _ _

theorem phaseSpeed_deriv : HasDerivAt (phaseSpeed p r) (radialAccel p.weight r) 0 := by
  unfold phaseSpeed radialAccel
  apply deriv_six
  intro i
  simp only [signedRoot_amp]
  exact rotate_accel _ _ _

theorem phaseCurve_maximum {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    regG ε (phaseCurve p r t) ≤ regG ε (phaseCurve p r 0) := by
  rw [phaseCurve_zero, phaseCurve, regG_array, regG_array]
  have hs := shifted_phase (phasePoint p r t) hε
  rwa [signedPartner, phasePoint_diag] at hs

end StrongAdditivity
