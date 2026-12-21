import StrongAdditivity.DirectSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy comparison by traces of powers

For a density matrix we compare the moments of its complement to the
identity. Abel summation gives the sign. The scalar expansion handles a
zero eigenvalue term by term, so no positive-definite cutoff is necessary.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

def increment (f : ℕ → ℝ) (k : ℕ) := (f (k + 2) - f (k + 1)) / ((k : ℝ) + 1)

theorem sum_increment_lower (f : ℕ → ℝ) (h : ∀ k, 0 ≤ f k) (h1 : f 1 = 0) (n : ℕ) :
    f (n + 1) / ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, increment f k := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine le_trans ?_ (add_le_add ih (le_refl _))
    rw [increment, sub_div]
    have he := div_le_div_of_nonneg_left (h (n+2))
      (show (0 : ℝ) < n + 1 by positivity) (le_add_of_nonneg_right zero_le_one)
    exact he.trans_eq (by ring)

theorem increment_compare {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) (h1 : f 1 = g 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, increment f k ≤ ∑ k ∈ Finset.range n, increment g k := by
  have ht := (div_nonneg (sub_nonneg.mpr (h (n+1))) (by positivity :
    (0 : ℝ) ≤ (n : ℝ) + 1)).trans
      (sum_increment_lower (fun k => g k - f k) (fun k => sub_nonneg.mpr (h k)) (by simp [h1]) n)
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  refine ht.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  unfold increment
  ring

theorem phi_limit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, increment (fun i => (1 - x) ^ i) k)
      atTop (𝓝 (phi x)) := by
  rcases h0.eq_or_lt with hx | hx
  · subst x
    simp [increment]
  have ht := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |1 - x| < 1 by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith)).mul_left (-x)
  rw [sub_sub_cancel, neg_mul_neg] at ht
  refine ht.tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [increment, pow_succ (1 - x) (k + 1)]
  ring

variable {A : Type} [Fintype A] [DecidableEq A]

def complementMoment (ρ : State A) (n : ℕ) := (((1 : CMatrix A) - ρ.matrix) ^ n).trace.re

theorem complement_spectral (ρ : State A) (n : ℕ) :
    complementMoment ρ n = ∑ i, (1 - ρ.pos.isHermitian.eigenvalues i) ^ n := by
  let U := ρ.pos.isHermitian.eigenvectorUnitary
  let d := ρ.pos.isHermitian.eigenvalues
  let f := Unitary.conjStarAlgAut ℂ (CMatrix A) U
  have he : (1 : CMatrix A) - ρ.matrix =
      f (diagonal fun i => ((1 - d i : ℝ) : ℂ)) := by
    have hd : (diagonal fun i => ((1 - d i : ℝ) : ℂ)) =
        (1 : CMatrix A) - diagonal (fun i => (d i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hd, map_sub, map_one]
    exact congrArg (fun M : CMatrix A => 1 - M) (spectral_state ρ)
  rw [complementMoment, he, ← map_pow, Matrix.diagonal_pow]
  have hd : ((fun i => ((1 - d i : ℝ) : ℂ)) ^ n) =
      (fun i => (((1 - d i) ^ n : ℝ) : ℂ)) := by
    funext i
    simp
  rw [hd]
  exact trace_unitary_conj_diagonal_ofReal_re U (fun i => (1 - d i) ^ n)

theorem complement_limit (ρ : State A) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, increment (complementMoment ρ) k)
      atTop (𝓝 (-entropy ρ)) := by
  rw [← g_state, g_spectral ρ.pos.isHermitian]
  have ht := tendsto_finsetSum Finset.univ fun i _ => phi_limit _
    ((spectrumLaw ρ).nonneg i) ((spectrumLaw ρ).le_one i)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [increment, complement_spectral, ← Finset.sum_div, Finset.sum_sub_distrib]
  rfl

theorem entropy_of_moments (ρ σ : State A)
    (h : ∀ n, complementMoment ρ n ≤ complementMoment σ n) :
    entropy σ ≤ entropy ρ := by
  have he : complementMoment ρ 1 = complementMoment σ 1 := by
    simp only [complementMoment, pow_one, Matrix.trace_sub, ρ.trace_eq_one, σ.trace_eq_one]
  exact neg_le_neg_iff.mp (le_of_tendsto_of_tendsto
    (complement_limit ρ) (complement_limit σ) (Eventually.of_forall (increment_compare h he)))

end StrongAdditivity
