import StrongAdditivity.Mixture
import QIT.States.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed

/-!
# Convex roofs of continuous pure-state functions

The convex hull lives in density-matrix space times the real cost coordinate.
Projecting its compact fiber yields an actual minimum. All ensembles below are
finite, with no a priori constraint on the number of labels.
-/

noncomputable section
namespace StrongAdditivity
open QIT Set
open scoped Matrix.Norms.Elementwise

variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι]

/-- All attainable (barycenter, mean cost) pairs. -/
def graphHull (g : PureVector A → ℝ) : Set (CMatrix A × ℝ) :=
  convexHull ℝ (range fun x => (x.state.matrix, g x))

def costs (g : PureVector A → ℝ) (ρ : State A) : Set ℝ := {t | (ρ.matrix, t) ∈ graphHull g}

def roof (g : PureVector A → ℝ) (ρ : State A) : ℝ := sInf (costs g ρ)

variable {g : PureVector A → ℝ}

theorem graphHull_compact (hg : Continuous g) : IsCompact (graphHull g) :=
  isCompact_hull ((State.continuous_matrix.comp PureVector.state_continuous).prodMk hg)

theorem costs_compact (hg : Continuous g) (ρ : State A) : IsCompact (costs g ρ) := by
  have h : costs g ρ = Prod.snd '' (graphHull g ∩ {q | q.1 = ρ.matrix}) := by
    ext t
    constructor
    · intro ht
      exact ⟨(ρ.matrix, t), ⟨ht, rfl⟩, rfl⟩
    · rintro ⟨⟨m, b⟩, ⟨hm, he⟩, rfl⟩
      change m = ρ.matrix at he
      subst m
      exact hm
  rw [h]
  exact ((graphHull_compact hg).inter_right
    (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem costs_mix (w : Law ι) (x : ι → State A) (t : ι → ℝ)
    (h : ∀ i, t i ∈ costs g (x i)) :
    ∑ i, w i * t i ∈ costs g (w.mix x) := by
  change ((w.mix x).matrix, ∑ i, w i * t i) ∈ graphHull g
  rw [Law.mix_matrix, prod_mk_sum]
  exact (convex_convexHull ℝ _).sum_mem (z := fun i => ((x i).matrix, t i))
    (fun i _ => w.nonneg i) w.sum (fun i _ => h i)

theorem pure_cost (g : PureVector A → ℝ) (x : PureVector A) : g x ∈ costs g x.state :=
  subset_convexHull ℝ _ (mem_range_self x)

theorem costs_pure_mix (g : PureVector A → ℝ) (w : Law ι) (x : ι → PureVector A) :
    ∑ i, w i * g (x i) ∈ costs g (w.mix fun i => (x i).state) :=
  costs_mix w _ _ (fun i => pure_cost g (x i))

theorem costs_nonempty (g : PureVector A → ℝ) (ρ : State A) : (costs g ρ).Nonempty := by
  have h := costs_pure_mix g (spectrumLaw ρ) (eigenket ρ)
  rw [spectral_mix] at h
  exact ⟨_, h⟩

theorem roof_mem (hg : Continuous g) (ρ : State A) : roof g ρ ∈ costs g ρ :=
  (costs_compact hg ρ).sInf_mem (costs_nonempty g ρ)

theorem roof_le (hg : Continuous g) {ρ : State A} {c : ℝ} (hc : c ∈ costs g ρ) :
    roof g ρ ≤ c := csInf_le (costs_compact hg ρ).bddBelow hc

theorem roof_pure_le (hg : Continuous g) (x : PureVector A) : roof g x.state ≤ g x :=
  roof_le hg (pure_cost g x)

theorem roof_convex (hg : Continuous g) (w : Law ι) (x : ι → State A) :
    roof g (w.mix x) ≤ ∑ i, w i * roof g (x i) :=
  roof_le hg (costs_mix w x _ fun i => roof_mem hg (x i))

theorem roof_le_mean (hg : Continuous g) (w : Law ι) (x : ι → PureVector A) :
    roof g (w.mix fun i => (x i).state) ≤ ∑ i, w i * g (x i) :=
  roof_le hg (costs_pure_mix g w x)

theorem exists_ensemble_of_cost {ρ : State A} {t : ℝ} (ht : t ∈ costs g ρ) :
    ∃ (I : Type) (_ : Fintype I) (w : Law I) (x : I → PureVector A),
      (∀ i, 0 < w i) ∧ w.mix (fun i => (x i).state) = ρ ∧ ∑ i, w i * g (x i) = t := by
  change (ρ.matrix, t) ∈ convexHull ℝ (range fun x => (x.state.matrix, g x)) at ht
  obtain ⟨I, inst, w, x, hw, _, he⟩ := exists_sum_of_mem_hull ht
  change ∑ i, (w i • (x i).state.matrix, w i * g (x i)) = (ρ.matrix, t) at he
  rw [← prod_mk_sum] at he
  exact ⟨I, inst, w, x, hw, State.ext (congrArg Prod.fst he), congrArg Prod.snd he⟩

/-- The convex roof is attained by a finite ensemble with positive weights. -/
theorem roof_attained (hg : Continuous g) (ρ : State A) :
    ∃ (I : Type) (_ : Fintype I) (w : Law I) (x : I → PureVector A),
      (∀ i, 0 < w i) ∧ w.mix (fun i => (x i).state) = ρ ∧ ∑ i, w i * g (x i) = roof g ρ :=
  exists_ensemble_of_cost (roof_mem hg ρ)

/-- A linear cost can be arbitrary on the ambient matrix space. Hence the
test also applies at singular states. -/
theorem roof_le_of_tests (hg : Continuous g) (ρ : State A) {s : ℝ}
    (h : ∀ L : CMatrix A →ₗ[ℝ] ℝ, ∃ x : PureVector A,
      g x + L x.state.matrix ≤ s + L ρ.matrix) : roof g ρ ≤ s := by
  let : LocallyConvexSpace ℝ (CMatrix A) :=
    inferInstanceAs (LocallyConvexSpace ℝ (A → A → ℂ))
  obtain ⟨_, ht, hs⟩ := hull_cost_le_of_tests (p := fun x : PureVector A => x.state.matrix)
    (g := g) (graphHull_compact hg).isClosed (costs_nonempty g ρ) h
  exact (roof_le hg ht).trans hs

end StrongAdditivity
