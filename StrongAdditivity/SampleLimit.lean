import StrongAdditivity.Samples
import StrongAdditivity.DiagonalLimit
import StrongAdditivity.PenaltyTail

/-! # The gap at adaptive cutoffs and the diagonal limit for a sequence of samples -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    (w : u.Samples K C)

namespace Samples

def gap (k : ℕ → ℕ) (j : ℕ) : ℝ :=
  u.optimum K C * tupleMass (w j).Y - u.score K C (k j) (w j).Y

omit [DecidableEq I] [DecidableEq E] in
theorem gap_le (ho : w.Optimal) (k : ℕ → ℕ) (j : ℕ) :
    w.gap k j ≤ w.scale.x j ^ j + (4 * u.ε * u.penaltyFactor) * u.ratio ^ (k j) := by
  have h := u.score_tail K C (k j) (w j).N (w j).Y (w j).upper
  rw [gap]
  change _ ≤ (u.p ^ (w j).n)^j + _
  linarith only [ho j,h]

theorem fast_cutoff (ho : w.Optimal) (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    {k : ℕ → ℕ} (h : w.scale.Fast fun j => u.ratio ^ (k j)) :
    w.scale.Fast (w.gap k) := by
  apply (w.fast_power.add ((DecayScale.Moderate.const w.scale (4 * u.ε * u.penaltyFactor)).mul_fast h)).of_bound
  refine Eventually.of_forall fun j => ?_
  have h₁ : 0 ≤ w.gap k j := sub_nonneg.mpr (u.score_le hk hc _ _)
  rw [abs_of_nonneg h₁]
  exact w.gap_le ho k j

def DiagonalLimit : Prop :=
  ∃ (W : (j : ℕ) → I → CMatrix (w j).A) (z : (j : ℕ) → (w j).A → I → ℂ),
    (∀ j, tupleMass (W j) = tupleMass (w j).Y) ∧
    (∀ j, u.score K C (w j).N (W j) = u.score K C (w j).N (w j).Y) ∧
    Tendsto (fun j => tupleMass (diagonalTuple (z j) - W j)) atTop (𝓝 0)

omit [DecidableEq I] [DecidableEq E] in
theorem approximable (ho : w.Optimal) (h : w.DiagonalLimit) : u.Approximable K C := by
  obtain ⟨W,z,hm,hs,hz⟩ := h
  intro η hη
  obtain ⟨j,h₁,h₂⟩ := ((w.fast_power.tendsto.eventually (gt_mem_nhds hη)).and
    (hz.eventually (gt_mem_nhds (pow_pos hη 2)))).exists
  refine ⟨(w j).A,inferInstance,inferInstance,W j,(w j).N,z j,?_,?_,?_,le_of_lt h₂⟩
  · rw [hm]; exact (w j).lower
  · rw [hm]; exact (w j).upper
  · rw [hm,hs]
    exact (sub_le_sub_left (le_of_lt h₁) _).trans (ho j)

end Samples

theorem approximable_of_samples [Nonempty I] (u : Regulation I)
    {a : ℝ} (hk : RegularCoefficients K a) (hc : C.IsHermitian)
    (h : ∀ v : u.Samples K C, v.Optimal → v.DiagonalLimit) : u.Approximable K C := by
  obtain ⟨v,ho⟩ := u.samples_exist hk hc
  exact v.approximable ho (h v ho)

end StrongAdditivity.Regulation
