import StrongAdditivity.ProbeTrial
import StrongAdditivity.Probe

/-! # Uniform errors and mass bounds for first-order directions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples

/-- A rapid majorant for a whole family, allowing the index to vary with the sample. -/
theorem uniform_majorant {X : ℕ → Type*} [∀ j, Nonempty (X j)] {s : DecayScale}
    (f : (j : ℕ) → X j → ℝ) (h : ∀ a : (j : ℕ) → X j, s.Fast fun j => f j (a j)) :
    ∃ z : ℕ → ℝ, s.Fast z ∧ (∀ j, 0 ≤ z j) ∧ ∀ᶠ j in atTop, ∀ a, |f j a| ≤ z j := by
  classical
  have he (k : ℕ) : ∀ᶠ j in atTop, ∀ a, |f j a| ≤ s.x j ^ k := by
    have hx (j : ℕ) : ∃ a : X j,
        |f j a| ≤ s.x j ^ k → ∀ b, |f j b| ≤ s.x j ^ k := by
      by_cases hj : ∀ b, |f j b| ≤ s.x j ^ k
      · exact ⟨Classical.arbitrary _,fun _ => hj⟩
      obtain ⟨a,ha⟩ := not_forall.mp hj
      exact ⟨a,fun ht => (ha ht).elim⟩
    choose a ha using hx
    exact (h a k).mono fun j hj => ha j hj
  let z := fun j => max 0 (⨆ a, |f j a|)
  refine ⟨z,?_,fun _ => le_max_left _ _,?_⟩
  · intro k
    filter_upwards [he k] with j hj
    rw [abs_of_nonneg (show 0 ≤ z j from le_max_left _ _)]
    exact max_le (pow_nonneg (s.pos _).le _) (ciSup_le hj)
  · filter_upwards [he 0] with j hj
    intro a
    exact (le_ciSup (f := fun b => |f j b|) ⟨_,Set.forall_mem_range.mpr hj⟩ a).trans
      (le_max_right _ _)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq I] [DecidableEq A] in
theorem mass_triangle (U V : I → CMatrix A) :
    tupleMass (U + V) ≤ 2 * (tupleMass U + tupleMass V) := by
  rw [tupleMass_eq,tupleMass_eq,tupleMass_eq,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (pow_le_pow_left₀ (HS_nonneg _) (HS_add (U i) (V i)) 2).trans
  nlinarith [sq_nonneg (HS (U i) - HS (V i))]

variable {A' : ℕ → Type} [∀ j, Fintype (A' j)] {s : DecayScale}
    {U V : (j : ℕ) → I → CMatrix (A' j)}

omit [DecidableEq I] in
theorem moderate_plus (hu : s.Moderate fun j => tupleMass (U j))
    (hv : s.Moderate fun j => tupleMass (V j)) :
    s.Moderate (fun j => tupleMass (U j + V j)) :=
  ((DecayScale.Moderate.const s 2).mul (hu.add hv)).of_bound
    (Eventually.of_forall fun j => (abs_of_nonneg (tupleMass_nonneg _)).trans_le
      (mass_triangle (U j) (V j)))

omit [DecidableEq I] in
theorem moderate_scale {g : ℕ → ℝ} (hg : s.Moderate g)
    (hu : s.Moderate fun j => tupleMass (U j)) :
    s.Moderate (fun j => tupleMass (g j • U j)) := by
  simpa only [tupleMass_scale] using (hg.pow 2).mul hu

end StrongAdditivity.IntegralProbe
