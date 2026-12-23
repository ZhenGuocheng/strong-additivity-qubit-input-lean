import StrongAdditivity.SingularCoefficient
import StrongAdditivity.TrialRemainder

/-! # Uniform fourth-order expansion in rectangular dimensions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r b h : ℝ}

namespace SVDBasis
variable (s : SVDBasis V)

theorem right_bound {c : ℝ} (h : RelativeGram V Z c) (hr : Zᴴ*Z ≤ r • (Vᴴ*V)) :
    (s.coord Z)ᴴ * s.coord Z ≤ r • realDiag s.vals := by
  have he := conj_mono hr s.R.matrix
  rw [Matrix.mul_smul,Matrix.smul_mul,s.right_gram,
    ← Matrix.mul_assoc _ (s.R.matrix * _),← Matrix.mul_assoc s.R.matrixᴴ s.R.matrix,
    s.R.isometry,Matrix.one_mul,Matrix.mul_assoc _ s.R.matrixᴴ,
    s.R.isometry,Matrix.mul_one] at he
  rw [coord,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc] at he ⊢
  rw [← Matrix.mul_assoc s.L.matrix,← Matrix.mul_assoc (s.L.matrix * _),s.left_support h]
  exact he

/-- Fourth-order remainder with the right-Gram bound for the trial direction. -/
theorem fourth_right {c : ℝ} (hg : RelativeGram V Z c) (hZ : Zᴴ*Z ≤ r • (Vᴴ*V))
    (hb : 0 < b) (h : ℝ) :
    |G (twoCopy V Z b h) - G (twoCopy V Z b 0) - h^2 * s.curvature Z b| ≤
      (h^4/2*r^2/b^2) * hsSq V := by
  have hm : realDiag s.d * realDiag s.d = realDiag s.vals := by
    rw [realDiag_mul]
    exact congrArg realDiag (funext fun i => (sq _).symm)
  have hr := s.right_bound hg hZ
  rw [← hm] at hr
  have he := Shear.integral_bound s.pos hr hb h
  rw [s.schur_coefficient hg hb] at he
  rw [s.compress_trial hg,s.compress_trial hg,s.trace_vals]
  refine he.trans_eq ?_
  unfold vals
  ring

theorem fourth_error (hg : RelativeGram V Z r) (hb : 0 < b) (h : ℝ) :
    |G (twoCopy V Z b h) - G (twoCopy V Z b 0) - h^2 * s.curvature Z b| ≤
      (h^4/2*r^2/b^2) * hsSq V :=
  s.fourth_right hg hg.right hb h

end SVDBasis

end StrongAdditivity
