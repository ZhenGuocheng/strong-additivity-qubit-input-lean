import StrongAdditivity.Relabel
import StrongAdditivity.EntropyBounds
import Mathlib.Analysis.Subadditive

/-!
# Tensor powers and the regularized entanglement of formation

Tensor powers are actual density matrices. The first side holds all first
registers, as in Lean-QIT's `State.tensorPowerBipartite`. Fekete's lemma gives
the limit for every finite-dimensional state.
-/

noncomputable section
namespace StrongAdditivity
open QIT Filter
open scoped Topology

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def LocallySame (ρ : State (A × B)) (σ : State (C × D)) : Prop :=
  ∃ (e : A ≃ C) (f : B ≃ D), ρ.reindex (e.prodCongr f) = σ

theorem LocallySame.trans {ρ : State (A × B)} {σ : State (C × D)} {τ : State (E × F)}
    (h : LocallySame ρ σ) (g : LocallySame σ τ) : LocallySame ρ τ := by
  obtain ⟨e, f, rfl⟩ := h
  obtain ⟨u, v, rfl⟩ := g
  exact ⟨e.trans u, f.trans v, State.ext rfl⟩

theorem LocallySame.pair_left {ρ : State (A × B)} {σ : State (C × D)} (h : LocallySame ρ σ)
    (τ : State (E × F)) : LocallySame (pairProd τ ρ) (pairProd τ σ) := by
  obtain ⟨e, f, rfl⟩ := h
  exact ⟨_, _, (pairProd_relabel_right τ ρ e f).symm⟩

theorem LocallySame.formation {ρ : State (A × B)} {σ : State (C × D)}
    (h : LocallySame ρ σ) : EF ρ = EF σ := by
  obtain ⟨e, f, rfl⟩ := h
  exact (EF_relabel _ _ _).symm

theorem locallySame_assoc (ρ : State (A × B)) (σ : State (C × D)) (τ : State (E × F)) :
    LocallySame (pairProd (pairProd ρ σ) τ) (pairProd ρ (pairProd σ τ)) := by
  refine ⟨Equiv.prodAssoc A C E, Equiv.prodAssoc B D F, ?_⟩
  rw [pairProd_assoc]
  exact reindex_cancel _ _

def unitPair : State (PUnit.{1} × PUnit.{1}) := State.unit.prod State.unit

theorem unitPair_zero (ρ : State (A × B)) :
    ρ.tensorPowerBipartite 0 = unitPair := by
  apply State.ext
  ext i j
  change (1 : CMatrix PUnit.{1}) PUnit.unit PUnit.unit =
    (1 : CMatrix PUnit.{1}) i.1 j.1 * (1 : CMatrix PUnit.{1}) i.2 j.2
  have h : ∀ i j : PUnit.{1}, (1 : CMatrix PUnit.{1}) i j = 1 :=
    fun i j => by rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  exact (h _ _).trans (by rw [← one_mul (1 : ℂ)]; exact congrArg₂ (· * ·) (h _ _).symm (h _ _).symm)

theorem unit_pair_left (ρ : State (A × B)) : LocallySame (pairProd unitPair ρ) ρ := by
  refine ⟨Equiv.punitProd A, Equiv.punitProd B, ?_⟩
  apply State.ext
  ext i j
  simp [pairProd, unitPair, groupPairs, State.prod, State.unit, Equiv.punitProd,
    Equiv.prodPUnit, Equiv.prodProdProdComm]

@[simp] theorem EF_unit_left (ρ : State (A × B)) : EF (pairProd unitPair ρ) = EF ρ :=
  (unit_pair_left ρ).formation

@[simp] theorem EF_unit_right (ρ : State (A × B)) : EF (pairProd ρ unitPair) = EF ρ := by
  rw [EF_pairProd_comm, EF_unit_left]

@[simp] theorem EF_unit : EF unitPair = 0 := by
  refine le_antisymm ((EF_le_left _).trans ?_) (EF_nonneg _)
  rw [entropy, State.vonNeumann_punit_eq_zero, zero_mul]

/-- One further copy, with the two parties still grouped by side. -/
theorem power_succ (ρ : State (A × B)) (n : ℕ) :
    ρ.tensorPowerBipartite (n + 1) = pairProd ρ (ρ.tensorPowerBipartite n) := by
  apply State.ext
  rfl

theorem power_join (ρ : State (A × B)) (m n : ℕ) :
    LocallySame (pairProd (ρ.tensorPowerBipartite n) (ρ.tensorPowerBipartite m))
      (ρ.tensorPowerBipartite (m + n)) := by
  induction n with
  | zero =>
    rw [unitPair_zero]
    exact unit_pair_left _
  | succ n ih =>
    change LocallySame (pairProd (pairProd ρ (ρ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite m))
      (pairProd ρ (ρ.tensorPowerBipartite (m + n)))
    exact (locallySame_assoc _ _ _).trans (ih.pair_left ρ)

def blockEF (ρ : State (A × B)) (n : ℕ) : ℝ := EF (ρ.tensorPowerBipartite n)

theorem blockEF_subadditive (ρ : State (A × B)) : Subadditive (blockEF ρ) := by
  intro m n
  unfold blockEF
  rw [← (power_join ρ m n).formation, add_comm]
  exact EF_subadditive _ _

/-- The regularization in the Hayden–Horodecki–Terhal formula, in nats. -/
def EC (ρ : State (A × B)) := (blockEF_subadditive ρ).lim

theorem EC_limit (ρ : State (A × B)) :
    Tendsto (fun n : ℕ => EF (ρ.tensorPowerBipartite n) / n) atTop (𝓝 (EC ρ)) := by
  apply (blockEF_subadditive ρ).tendsto_lim
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (EF_nonneg _) (Nat.cast_nonneg _)

end StrongAdditivity
