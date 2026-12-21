import StrongAdditivity.Formation

/-!
# Rank-one measurements

Measuring the first register of a pure state gives a finite decomposition of
the other marginal. A zero-probability branch receives a normalized default
vector and contributes exactly zero.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {I A B : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Standard basis ket. -/
def basisKet (i : A) : PureVector A where
  amp := Pi.single i 1
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, single_dotProduct]
    simp

/-- Squared Euclidean norm, also the squared Hilbert-Schmidt norm after reshaping. -/
def mass {J : Type} [Fintype J] (v : J → ℂ) : ℝ := (rankOneMatrix v).trace.re

omit [DecidableEq A] in
theorem mass_nonneg (v : A → ℂ) : 0 ≤ mass v :=
  (rankOneMatrix_pos v).trace_nonneg.1

omit [DecidableEq A] in
theorem mass_zero_iff (v : A → ℂ) : mass v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hm : rankOneMatrix v = 0 := by
      by_contra hn
      exact (State.posSemidef_trace_ne_zero_of_ne_zero (rankOneMatrix_pos v) hn) h
    have ht := congrArg Matrix.trace hm
    rw [rankOneMatrix_trace, Matrix.trace_zero] at ht
    exact dotProduct_self_star_eq_zero.mp ht
  · rintro rfl
    simp [mass]

theorem mass_ket (x : PureVector A) : mass x.amp = 1 := by
  rw [mass, x.trace_rankOne_eq_one, Complex.one_re]

def normalized [Nonempty A] (v : A → ℂ) : PureVector A :=
  if h : 0 < mass v then PureVector.normalize v h
  else basisKet (Classical.arbitrary A)

theorem mass_smul_normalized [Nonempty A] (v : A → ℂ) :
    mass v • (normalized v).state.matrix = rankOneMatrix v := by
  rcases (mass_nonneg v).eq_or_lt with h | h
  · have hv := (mass_zero_iff v).mp h.symm
    rw [← h, zero_smul, hv]
    simp [rankOneMatrix]
  · rw [normalized, dite_eq_left h]
    erw [PureVector.normalize_state_matrix v h]
    change mass v • (((mass v)⁻¹ : ℝ) • rankOneMatrix v) = _
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

theorem normalized_mem [Nonempty A] {v : A → ℂ} {K : Submodule ℂ (A → ℂ)}
    (h : 0 < mass v) (hv : v ∈ K) : (normalized v).amp ∈ K := by
  rw [normalized, dite_eq_left h]
  exact K.smul_mem (((Real.sqrt (mass v))⁻¹ : ℝ) : ℂ) hv

/-- Unnormalized branch vector. -/
def slice (z : PureVector (I × A)) (i : I) : A → ℂ := fun j => z.amp (i, j)

theorem sum_slice (z : PureVector (I × A)) :
    ∑ i, rankOneMatrix (slice z i) = z.state.marginalB.matrix := by
  ext j k
  simp [Matrix.sum_apply, State.marginalB_matrix, partialTraceA, slice]

theorem mass_slice_sum (z : PureVector (I × A)) : ∑ i, mass (slice z i) = 1 := by
  unfold mass
  rw [← Complex.re_sum, ← Matrix.trace_sum, sum_slice, z.state.marginalB.trace_re_eq_one]

def outcome (z : PureVector (I × A)) : Law I :=
  ⟨fun i => mass (slice z i), fun _ => mass_nonneg _, mass_slice_sum z⟩

def branch (z : PureVector (I × A)) (i : I) : PureVector A :=
  let : Nonempty A := z.state.marginalB.nonempty
  normalized (slice z i)

theorem branch_matrix (z : PureVector (I × A)) (i : I) :
    outcome z i • (branch z i).state.matrix = rankOneMatrix (slice z i) := by
  let : Nonempty A := z.state.marginalB.nonempty
  exact mass_smul_normalized _

theorem branch_ensemble (z : PureVector (I × A)) :
    (outcome z).mix (fun i => (branch z i).state) = z.state.marginalB := by
  apply State.ext
  rw [Law.mix_matrix]
  simp_rw [branch_matrix]
  exact sum_slice z

theorem outcome_eq_diag (z : PureVector (I × A)) (i : I) :
    outcome z i = (z.state.marginalA.matrix i i).re := by
  change mass (slice z i) = _
  simp [mass, Matrix.trace, State.marginalA_matrix, partialTraceB, slice]

def retained (z : PureVector (I × (A × B))) : ℝ :=
  ∑ i, outcome z i * entropy (branch z i).state.marginalA

theorem EF_le_retained (z : PureVector (I × (A × B))) :
    EF z.state.marginalB ≤ retained z := by
  have h := EF_le_mean (outcome z) (branch z)
  rw [branch_ensemble] at h
  exact h

end StrongAdditivity
