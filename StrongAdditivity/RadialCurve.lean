import StrongAdditivity.Gain
import StrongAdditivity.PhaseCurve

/-! # Differentiation on the relative interior of any simplex face -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Matrix.Norms.L2Operator

/-- A coordinate can vanish identically along an open segment. -/
def FaceMotion (p : ℝ → Slot → ℝ) (r : Slot → ℝ) (t : ℝ) :=
  ∀ i, (HasDerivAt (fun s => p s i) (r i) t ∧ 0 < p t i) ∨
    ((∀ s, p s i = 0) ∧ r i = 0)

def classicalSpeed (p r : Slot → ℝ) := ∑ i, (Real.log (p i) + 1) * r i

def fisher (p r : Slot → ℝ) := ∑ i, r i ^ 2 / p i

variable {p : ℝ → Slot → ℝ} {r : Slot → ℝ} {t : ℝ}

theorem FaceMotion.amplitudes (h : FaceMotion p r t) :
    HasDerivAt (fun s => signedArray (p s)) (radialSpeed (p t) r) t := by
  unfold signedArray signedReal radialSpeed
  apply deriv_six
  intro i
  rcases h i with ⟨hi,hp⟩ | ⟨hi,hr⟩
  · exact (deriv_sqrt_speed hi hp).ofReal_comp.const_mul _
  · simp only [hi, hr, Real.sqrt_zero, ampSpeed, zero_mul, Complex.ofReal_zero, mul_zero]
    exact hasDerivAt_const _ _

theorem FaceMotion.speeds (h : FaceMotion p r t) :
    HasDerivAt (fun s => radialSpeed (p s) r) (radialAccel (p t) r) t := by
  unfold radialSpeed radialAccel
  apply deriv_six
  intro i
  rcases h i with ⟨hi,hp⟩ | ⟨hi,hr⟩
  · exact (deriv_ampSpeed hi hp).ofReal_comp.const_mul _
  · simp [hi, hr, ampSpeed, ampAccel]
    exact hasDerivAt_const _ _

theorem FaceMotion.classical (h : FaceMotion p r t) :
    HasDerivAt (fun s => ∑ i, phi (p s i)) (classicalSpeed (p t) r) t := by
  unfold classicalSpeed
  apply HasDerivAt.fun_sum (A := fun i s => phi (p s i))
  intro i _
  rcases h i with ⟨hi,hp⟩ | ⟨hi,hr⟩
  · exact (deriv_phi hp).comp t hi
  · simp only [hi, hr, mul_zero]
    exact hasDerivAt_const _ _

theorem FaceMotion.classical_second (h : FaceMotion p r t) :
    HasDerivAt (fun s => classicalSpeed (p s) r) (fisher (p t) r) t := by
  unfold classicalSpeed fisher
  apply HasDerivAt.fun_sum (A := fun i s => (Real.log (p s i) + 1) * r i)
  intro i _
  rcases h i with ⟨hi,hp⟩ | ⟨hi,hr⟩
  · have hh := ((hi.log hp.ne').add_const 1).mul_const (r i)
    convert! hh using 1
    ring
  · simp only [hi, hr, mul_zero, div_zero]
    exact hasDerivAt_const _ _

theorem FaceMotion.energy (h : FaceMotion p r t) :
    4 * hsSq (radialSpeed (p t) r) = fisher (p t) r := by
  rw [radialSpeed, sixArray_energy, Finset.mul_sum, fisher]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, orientation_norm, one_mul, Complex.normSq_ofReal, ← sq]
  rcases h i with ⟨_,hp⟩ | ⟨hi,_⟩
  · exact ampSpeed_sq _ hp
  · simp [hi, ampSpeed]

end StrongAdditivity
