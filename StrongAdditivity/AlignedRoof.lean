import StrongAdditivity.PhaseEnsemble

/-! # The formation bound for a phase-aligned ensemble -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {T B E : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

omit [DecidableEq T] in
theorem proportional_inner (a b : ℝ) (v : T → ℂ) :
    ∑ k, (a : ℂ) * v k * star ((b : ℂ) * v k) = ((a * b * mass v : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, ← trace_ket_real, rankOneMatrix_trace, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem aligned_roof (z : PureVector (T × (B × E)))
    (u : T → B → ℂ) (d : B → E → ℝ) (L : Matrix E T ℂ)
    (hu : ∀ k i, star (u k i) * u k i = 1) (hd : ∀ i j, 0 ≤ d i j)
    (he : ∀ i j k, u k i * z.amp (k,i,j) = (d i j : ℂ) * L j k) :
    EF z.state.marginalB ≤ ent (rootKet (diagProb z.state.marginalB)) := by
  have hp (i : B) (j : E) : diagProb z.state.marginalB (i,j) =
      (d i j) ^ 2 * mass (L j) := by
    have ht : z.state.marginalB.matrix (i,j) (i,j) =
        (((d i j) ^ 2 * mass (L j) : ℝ) : ℂ) := by
      rw [sq, ← proportional_inner, State.marginalB_matrix, partialTraceA]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← he, star_mul]
      change z.amp (k,i,j) * star (z.amp (k,i,j)) = _
      linear_combination -z.amp (k,i,j) * star (z.amp (k,i,j)) * hu k i
    exact congrArg Complex.re ht
  have hv (i : B) (j : E) : (rootKet (diagProb z.state.marginalB)).amp (i,j) =
      ((d i j * √(mass (L j)) : ℝ) : ℂ) := by
    change (Real.sqrt (diagProb z.state.marginalB (i,j)) : ℂ) = _
    rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd _ _)]
  apply EF_phase_bound z u hu
  intro i i'
  rw [Finset.sum_comm, State.marginalA_matrix, partialTraceB]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [he]
  rw [proportional_inner]
  change _ = (rootKet (diagProb z.state.marginalB)).amp (i,j) *
    star ((rootKet (diagProb z.state.marginalB)).amp (i',j))
  rw [hv, hv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  nlinarith only [congrArg (fun r => d i j * d i' j * r) (Real.sq_sqrt (mass_nonneg (L j)))]

end StrongAdditivity
