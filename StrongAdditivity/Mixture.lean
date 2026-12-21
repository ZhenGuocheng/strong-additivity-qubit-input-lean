import StrongAdditivity.Convex
import QIT.Classical.Ensemble
import QIT.Core.Pure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order

/-!
# Finite mixtures of quantum states

We use real weights and give a direct bridge to Lean-QIT's ensembles.
In particular, every state admits a finite pure-state decomposition.
-/

noncomputable section
namespace StrongAdditivity

open QIT Matrix
open scoped ComplexOrder MatrixOrder NNReal

variable {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]

namespace Law

def ensemble (w : Law ι) (x : ι → State A) : Ensemble ι A where
  probs i := ⟨w i, w.nonneg i⟩
  weights_sum := by
    apply NNReal.eq
    exact (NNReal.coe_sum _ _).trans w.sum
  states := x

def mix (w : Law ι) (x : ι → State A) : State A := (w.ensemble x).averageState

theorem mix_matrix (w : Law ι) (x : ι → State A) :
    (w.mix x).matrix = ∑ i, w i • (x i).matrix := rfl

@[simp] theorem mix_const (w : Law ι) (ρ : State A) : w.mix (fun _ => ρ) = ρ := by
  apply State.ext
  rw [mix_matrix, ← Finset.sum_smul, w.sum, one_smul]

theorem mix_marginalA (w : Law ι) (x : ι → State (A × B)) :
    (w.mix x).marginalA = w.mix fun i => (x i).marginalA := by
  apply State.ext
  ext a b
  simp only [State.marginalA_matrix, mix_matrix, partialTraceB, Matrix.sum_apply,
    Matrix.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mix_marginalB (w : Law ι) (x : ι → State (A × B)) :
    (w.mix x).marginalB = w.mix fun i => (x i).marginalB := by
  apply State.ext
  ext a b
  simp only [State.marginalB_matrix, mix_matrix, partialTraceA, Matrix.sum_apply,
    Matrix.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mix_reindex (w : Law ι) (x : ι → State A) (e : A ≃ B) :
    (w.mix x).reindex e = w.mix fun i => (x i).reindex e := by
  apply State.ext
  ext a b
  simp [State.reindex_matrix, mix_matrix, Matrix.sum_apply]

theorem mix_prod_left (w : Law ι) (x : ι → State A) (σ : State B) :
    (w.mix x).prod σ = w.mix fun i => (x i).prod σ := by
  apply State.ext
  ext a b
  simp [State.prod, mix_matrix, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem mix_prod_right (w : Law ι) (ρ : State A) (y : ι → State B) :
    ρ.prod (w.mix y) = w.mix fun i => ρ.prod (y i) := by
  apply State.ext
  ext a b
  simp [State.prod, mix_matrix, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

end Law

/-- The eigenvalues of a state, including zeros, form a probability law. -/
def spectrumLaw (ρ : State A) : Law A :=
  ⟨ρ.pos.isHermitian.eigenvalues, ρ.pos.eigenvalues_nonneg, by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one⟩

/-- A column of a unitary is a normalized pure vector. -/
def unitaryColumn (U : Matrix.unitaryGroup A ℂ) (j : A) : PureVector A where
  amp i := (U : CMatrix A) i j
  trace_rankOne_eq_one := by
    have h := congrArg (fun M : CMatrix A => M j j) (Unitary.coe_star_mul_self U)
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    simp only [Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply]
    simpa only [mul_comm] using h

def eigenket (ρ : State A) : A → PureVector A := unitaryColumn ρ.pos.isHermitian.eigenvectorUnitary

/-- Spectral resolution. This supplies a feasible point for every convex roof. -/
theorem spectral_mix (ρ : State A) :
    (spectrumLaw ρ).mix (fun i => (eigenket ρ i).state) = ρ := by
  apply State.ext
  rw [Law.mix_matrix]
  refine Eq.trans ?_ ρ.pos.isHermitian.spectral_theorem.symm
  ext j k
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, PureVector.state_matrix_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  let U : CMatrix A := ρ.pos.isHermitian.eigenvectorUnitary
  let r : ℂ := ↑(ρ.pos.isHermitian.eigenvalues i)
  change r * (U j i * star (U k i)) = U j i * r * star (U k i)
  ring

end StrongAdditivity
