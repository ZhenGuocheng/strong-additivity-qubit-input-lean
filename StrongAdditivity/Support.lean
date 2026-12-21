import QIT.Core.Pure
import Mathlib.Analysis.Matrix.Order

/-!
# Supports and Schmidt ranks

The support is the column space over the complex numbers. The upper-rank
condition quantifies over the whole support, including linear combinations.
-/

noncomputable section
namespace StrongAdditivity

open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def supp (ρ : State A) : Submodule ℂ (A → ℂ) := LinearMap.range ρ.matrix.mulVecLin

theorem rank_eq_dim (ρ : State A) : ρ.matrix.rank = Module.finrank ℂ (supp ρ) := rfl

theorem rank_mono {ρ σ : State A} (h : supp ρ ≤ supp σ) :
    ρ.matrix.rank ≤ σ.matrix.rank := Submodule.finrank_mono h

theorem mem_supp_iff (ρ : State A) (x : A → ℂ) :
    x ∈ supp ρ ↔ ∀ y, ρ.matrix *ᵥ y = 0 → star y ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ y hy
    change star y ⬝ᵥ ρ.matrix *ᵥ v = 0
    have h := congrArg star hy
    rw [star_mulVec, ρ.pos.isHermitian.eq, star_zero] at h
    rw [dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    by_contra hn
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_le_ker_of_notMem hn
    let y : A → ℂ := fun i => star (f (Pi.single i 1))
    have he (z : A → ℂ) : star y ⬝ᵥ z = f z := by
      calc
        star y ⬝ᵥ z = ∑ i, f (z i • Pi.single i 1) := by
          simp [dotProduct, y, mul_comm]
        _ = f z := by rw [← map_sum, ← pi_eq_sum_univ']
    have hy : star y ᵥ* ρ.matrix = 0 := by
      apply dotProduct_eq_zero
      intro z
      rw [← dotProduct_mulVec, he]
      exact hf (LinearMap.mem_range_self ρ.matrix.mulVecLin z)
    have hz : ρ.matrix *ᵥ y = 0 := by
      apply star_injective
      rw [star_mulVec, ρ.pos.isHermitian.eq, hy, star_zero]
    exact hfx ((he x).symm.trans (h y hz))

theorem supp_le_of_kernel {ρ σ : State A}
    (h : ∀ y, σ.matrix *ᵥ y = 0 → ρ.matrix *ᵥ y = 0) : supp ρ ≤ supp σ := by
  intro x hx
  exact (mem_supp_iff σ x).mpr fun y hy => (mem_supp_iff ρ x).mp hx y (h y hy)

theorem ket_norm (x : PureVector A) : star x.amp ⬝ᵥ x.amp = 1 := by
  rw [dotProduct_comm]
  exact (rankOneMatrix_trace x.amp).symm.trans x.trace_rankOne_eq_one

theorem projector_apply (x : PureVector A) (y : A → ℂ) :
    x.state.matrix *ᵥ y = (star x.amp ⬝ᵥ y) • x.amp := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem ket_mem_supp (x : PureVector A) : x.amp ∈ supp x.state :=
  ⟨x.amp, by rw [Matrix.mulVecLin_apply, projector_apply, ket_norm, one_smul]⟩

theorem mem_supp_pure (x : PureVector A) (y : A → ℂ) :
    y ∈ supp x.state ↔ ∃ c : ℂ, c • x.amp = y := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (projector_apply x z).symm⟩
  · rintro ⟨c, rfl⟩
    exact (supp x.state).smul_mem c (ket_mem_supp x)

theorem pure_eq_of_mem {x y : PureVector A} (h : y.amp ∈ supp x.state) :
    y.state = x.state := by
  obtain ⟨c, hc⟩ := (mem_supp_pure x _).mp h
  have he : y.state.matrix = (c * star c) • x.state.matrix := by
    ext i j
    simp only [PureVector.state_matrix_apply, ← hc, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul]
    ring
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_smul, y.state.trace_eq_one, x.state.trace_eq_one, smul_eq_mul, mul_one] at ht
  exact State.ext (by rw [he, ← ht, one_smul])

/-- Reshape amplitudes as the coefficient matrix of a bipartite vector. -/
def coeff {I J : Type} (v : I × J → ℂ) : Matrix I J ℂ := Matrix.of fun i j => v (i, j)

def schmidtRank {I J : Type} [Fintype J] (v : I × J → ℂ) := (coeff v).rank

theorem pure_left (x : PureVector (A × B)) :
    x.state.marginalA.matrix = coeff x.amp * (coeff x.amp)ᴴ := by
  ext i j
  simp [State.marginalA_matrix, partialTraceB, Matrix.mul_apply, coeff]

theorem pure_right (x : PureVector (A × B)) :
    x.state.marginalB.matrix = (coeff x.amp)ᵀ * ((coeff x.amp)ᵀ)ᴴ := by
  ext i j
  simp [State.marginalB_matrix, partialTraceA, Matrix.mul_apply, coeff]

theorem rank_left (x : PureVector (A × B)) :
    x.state.marginalA.matrix.rank = schmidtRank x.amp := by
  rw [pure_left, Matrix.rank_self_mul_conjTranspose]
  rfl

theorem rank_right (x : PureVector (A × B)) :
    x.state.marginalB.matrix.rank = schmidtRank x.amp := by
  rw [pure_right, Matrix.rank_self_mul_conjTranspose, Matrix.rank_transpose]
  rfl

/-- The condition `u(K) ≤ r`, stated without choosing a maximizing vector. -/
def UpperRankLE (K : Submodule ℂ (A × B → ℂ)) (r : ℕ) : Prop :=
  ∀ x ∈ K, schmidtRank x ≤ r

/-- The disjunction (1A) or (1B) of Theorem 1. -/
def Eligible (ρ : State (A × B)) : Prop := ρ.matrix.rank ≤ 2 ∨ UpperRankLE (supp ρ) 2

theorem Eligible.of_subset {ρ σ : State (A × B)} (hσ : Eligible σ)
    (h : supp ρ ≤ supp σ) : Eligible ρ :=
  hσ.imp (fun hr => (rank_mono h).trans hr) (fun hu x hx => hu x (h hx))

end StrongAdditivity
