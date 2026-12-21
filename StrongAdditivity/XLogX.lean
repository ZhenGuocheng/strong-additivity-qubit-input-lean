import StrongAdditivity.Branches
import QIT.States.Schatten

/-! # The homogeneous terms of the scalar-reduction objective

We use continuous functional calculus for `φ(t) = t log t`. The identities
below are valid for singular matrices and zero blocks.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

def phi (t : ℝ) := t * Real.log t

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]
@[simp] theorem phi_one : phi 1 = 0 := by simp [phi]

theorem phi_mul (p t : ℝ) : phi (p * t) = phi p * t + p * phi t := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases ht : t = 0
  · simp [ht]
  simp only [phi, Real.log_mul hp ht]
  ring

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

def g (P : CMatrix A) := (cfc phi P).trace.re

def G (X : Matrix A B ℂ) := g (X * Xᴴ)

theorem g_of_spectrum (U : Matrix.unitaryGroup A ℂ) (d : A → ℝ) :
    g ((U : CMatrix A) * Matrix.diagonal (fun i => (d i : ℂ)) * star (U : CMatrix A)) =
      ∑ i, phi (d i) := by
  rw [g, cfc_unitary_conj_diagonal_ofReal]
  exact trace_unitary_conj_diagonal_ofReal_re U (fun i => phi (d i))

theorem g_diagonal (d : A → ℝ) :
    g (Matrix.diagonal (fun i => (d i : ℂ))) = ∑ i, phi (d i) := by
  simpa using g_of_spectrum (1 : Matrix.unitaryGroup A ℂ) d

theorem spectral_state (ρ : State A) :
    let U := ρ.pos.isHermitian.eigenvectorUnitary
    let d := ρ.pos.isHermitian.eigenvalues
    ρ.matrix = (U : CMatrix A) * Matrix.diagonal (fun i => (d i : ℂ)) *
      star (U : CMatrix A) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using ρ.pos.isHermitian.spectral_theorem

theorem spectral_smul (ρ : State A) (p : ℝ) :
    let U := ρ.pos.isHermitian.eigenvectorUnitary
    let d := ρ.pos.isHermitian.eigenvalues
    p • ρ.matrix = (U : CMatrix A) * Matrix.diagonal (fun i => ((p * d i : ℝ) : ℂ)) *
      star (U : CMatrix A) := by
  dsimp only
  conv_lhs => rw [spectral_state ρ]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply, Complex.real_smul]

theorem eigenvalue_sum (ρ : State A) : ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 := by
  have ht := ρ.trace_re_eq_one
  rw [spectral_state ρ, trace_unitary_conj_diagonal_ofReal_re] at ht
  exact ht

/-- No lower bound on the spectrum is needed. -/
theorem g_scaled_state (ρ : State A) (p : ℝ) :
    g (p • ρ.matrix) = phi p - p * entropy ρ := by
  rw [spectral_smul, g_of_spectrum, entropy_spectral]
  simp_rw [phi_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, eigenvalue_sum, mul_one, ← Finset.mul_sum,
    mul_neg, sub_neg_eq_add]
  rfl

theorem g_state (ρ : State A) : g ρ.matrix = -entropy ρ := by
  simpa using g_scaled_state ρ 1

theorem G_unit (x : PureVector (A × B)) : G (coeff x.amp) = -ent x := by
  rw [G, ← pure_left, g_state]
  rfl

theorem G_branch (y : PureVector (I × (A × B))) (i : I) :
    G (coeff (slice y i)) = phi (outcome y i) - outcome y i * ent (branch y i) := by
  have he : coeff (slice y i) * (coeff (slice y i))ᴴ =
      outcome y i • (branch y i).state.marginalA.matrix := by
    ext a b
    simp only [State.marginalA_matrix, partialTraceB, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, coeff, Matrix.of_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (congrArg (fun M : CMatrix (A × B) => M (a, j) (b, j)) (branch_matrix y i)).symm
  rw [G, he, g_scaled_state]
  rfl

end StrongAdditivity
