import StrongAdditivity.SequenceNorm

/-! # Finite sums and a common growth bound for a finite family -/

noncomputable section
namespace StrongAdditivity.DecayScale
open Matrix QIT Filter Topology
open scoped Matrix.Norms.L2Operator

variable {s : DecayScale} {I : Type} [Fintype I] {f : I → ℕ → ℝ}

theorem Fast.sum (h : ∀ i, s.Fast (f i)) : s.Fast (fun j => ∑ i, f i j) := by
  classical
  suffices ∀ p : Finset I, s.Fast (fun j => ∑ i ∈ p, f i j) from this Finset.univ
  intro p
  induction p using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Fast.zero s
  | @insert a p ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem Moderate.sum (h : ∀ i, s.Moderate (f i)) : s.Moderate (fun j => ∑ i, f i j) := by
  classical
  suffices ∀ p : Finset I, s.Moderate (fun j => ∑ i ∈ p, f i j) from this Finset.univ
  intro p
  induction p using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Moderate.const s 0
  | @insert a p ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem Moderate.uniform (h : ∀ i, s.Moderate (f i)) :
    ∃ b : ℕ → ℝ, s.Moderate b ∧ (∀ j, 1 ≤ b j) ∧ ∀ j i, f i j ≤ b j := by
  refine ⟨fun j => 1 + ∑ i, |f i j|, (Moderate.const s 1).add
    (Moderate.sum (f := fun i j => |f i j|) fun i => (h i).abs),fun j => ?_,fun j i => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun k => |f k j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem Poly.uniform {X : I → SeqMat A} (h : ∀ i, s.Poly (X i)) :
    ∃ b : ℕ → ℝ, s.Moderate b ∧ (∀ j, 1 ≤ b j) ∧ ∀ j i, ‖X i j‖ ≤ b j :=
  Moderate.uniform (f := fun i j => ‖X i j‖) h

end StrongAdditivity.DecayScale
