import StrongAdditivity.Inheritance
import StrongAdditivity.Roof
import StrongAdditivity.Entropy

/-!
# Entanglement of formation

The optimization defining the roof is an attained minimum over all finite decompositions.
No assumption about the rank of a minimizing ensemble is needed.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]

/-- To lower-bound a roof at a state it suffices to test all decompositions
whose entries have strictly positive weights. -/
theorem le_roof {g : PureVector A → ℝ} (hg : Continuous g) (ρ : State A) {c : ℝ}
    (h : ∀ (I : Type) [Fintype I] (w : Law I) (x : I → PureVector A),
      (∀ i, 0 < w i) → w.mix (fun i => (x i).state) = ρ → c ≤ ∑ i, w i * g (x i)) :
    c ≤ roof g ρ := by
  obtain ⟨I, inst, w, x, hw, hρ, ht⟩ := roof_attained hg ρ
  exact (h I w x hw hρ).trans_eq ht

theorem le_roof_of_support {g : PureVector A → ℝ} (hg : Continuous g) (ρ : State A) {c : ℝ}
    (h : ∀ x : PureVector A, x.amp ∈ supp ρ → c ≤ g x) : c ≤ roof g ρ := by
  apply le_roof hg
  intro I inst w x _ he
  refine (w.mean_const c).symm.trans_le (w.mean_mono (f := fun _ => c) (g := fun i => g (x i)) ?_)
  intro i hi
  exact h (x i) (he ▸ w.ket_mem_mix x hi)

theorem roof_pure {g : PureVector A → ℝ} (hg : Continuous g)
    (hinv : ∀ x y, x.state = y.state → g x = g y) (x : PureVector A) :
    roof g x.state = g x := by
  refine (roof_pure_le hg x).antisymm (le_roof_of_support hg _ ?_)
  intro y hy
  exact (hinv y x (pure_eq_of_mem hy)).ge

theorem roof_nonneg {g : PureVector A → ℝ} (hg : Continuous g) (h : ∀ x, 0 ≤ g x) (ρ : State A) :
    0 ≤ roof g ρ := le_roof_of_support hg ρ fun x _ => h x

/-- Entanglement of formation for the bipartition `A : B`, in nats. -/
def EF (ρ : State (A × B)) : ℝ := roof ent ρ

theorem EF_attained (ρ : State (A × B)) :
    ∃ (I : Type) (_ : Fintype I) (w : Law I) (x : I → PureVector (A × B)),
      (∀ i, 0 < w i) ∧ w.mix (fun i => (x i).state) = ρ ∧
        ∑ i, w i * entropy (x i).state.marginalA = EF ρ :=
  roof_attained ent_continuous ρ

theorem EF_le_mean (w : Law ι) (x : ι → PureVector (A × B)) :
    EF (w.mix fun i => (x i).state) ≤ ∑ i, w i * entropy (x i).state.marginalA :=
  roof_le_mean ent_continuous w x

theorem EF_convex (w : Law ι) (x : ι → State (A × B)) :
    EF (w.mix x) ≤ ∑ i, w i * EF (x i) := roof_convex ent_continuous w x

theorem EF_nonneg (ρ : State (A × B)) : 0 ≤ EF ρ :=
  roof_nonneg ent_continuous (fun x => entropy_nonneg x.state.marginalA) ρ

@[simp] theorem EF_pure (x : PureVector (A × B)) :
    EF x.state = entropy x.state.marginalA := by
  change roof ent x.state = ent x
  apply roof_pure ent_continuous
  intro y z he
  unfold ent
  rw [he]

/-- It suffices to compare with one pure state for every linear cost. -/
theorem EF_le_of_tests (ρ : State (A × B)) {s : ℝ}
    (h : ∀ L : CMatrix (A × B) →ₗ[ℝ] ℝ, ∃ x : PureVector (A × B),
      entropy x.state.marginalA + L x.state.matrix ≤ s + L ρ.matrix) : EF ρ ≤ s :=
  roof_le_of_tests ent_continuous ρ h

end StrongAdditivity
