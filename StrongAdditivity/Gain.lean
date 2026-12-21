import StrongAdditivity.SixArray
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # A continuous regularization of the six-coordinate gain -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

def signedReal (v : Slot → ℝ) := sixArray (fun i => orientation i.2 * (v i : ℂ))

def signedArray (p : Slot → ℝ) := signedReal (fun i => √(p i))

def gainAt (ε : ℝ) (p : Slot → ℝ) := regG ε (signedArray p) - ∑ i, phi (p i)

theorem signedArray_ket (p : Law Slot) : signedArray p.weight = sixArray (signedRoot p).amp := by
  simp only [signedArray, signedReal, funext (signedRoot_amp p)]

theorem gainAt_zero (p : Law Slot) : gainAt 0 p.weight = signedGain p := by
  rw [gainAt, signedArray_ket, regG_array, zero_smul, add_zero, g_state, signedGain,
    signal, output_eq_left, ← liftKet_state]
  unfold shannon triangleState phi
  ring

theorem continuous_signedArray : Continuous signedArray := by
  apply continuous_matrix
  apply six_induction
  · intro i
    simp only [signedArray, signedReal, six_off]
    exact continuous_const
  · intro s
    simp only [signedArray, signedReal, six_on]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply s).sqrt)

theorem continuous_g_hermitian {T : Type} [TopologicalSpace T] {A : Type}
    [Fintype A] [DecidableEq A] {M : T → CMatrix A} (hM : Continuous M)
    (hh : ∀ t, (M t).IsHermitian) : Continuous (fun t => g (M t)) := by
  have hf : Continuous phi := Real.continuous_mul_log
  have hc := hM.cfc_of_mem_nhdsSet (p := IsSelfAdjoint) (s := Set.univ) phi univ_mem
    (fun t => (hh t).isSelfAdjoint) hf.continuousOn
  exact Complex.continuous_re.comp (Continuous.matrix_trace hc)

theorem continuous_gainAt {T : Type} [TopologicalSpace T] {ε : T → ℝ} {p : T → Slot → ℝ}
    (hε : Continuous ε) (hp : Continuous p) : Continuous (fun t => gainAt (ε t) (p t)) := by
  have hX : Continuous (fun t => signedArray (p t)) := continuous_signedArray.comp hp
  have hM : Continuous (fun t => regGram (ε t) (signedArray (p t))) :=
    (hX.mul hX.matrix_conjTranspose).add (hε.smul continuous_const)
  have hh (t : T) : (regGram (ε t) (signedArray (p t))).IsHermitian := by
    simp [Matrix.IsHermitian, regGram]
  exact (continuous_g_hermitian hM hh).sub (continuous_finsetSum _
    fun i _ => Real.continuous_mul_log.comp ((continuous_apply i).comp hp))

end StrongAdditivity
