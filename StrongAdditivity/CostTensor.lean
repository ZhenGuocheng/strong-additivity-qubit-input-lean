import StrongAdditivity.CostScheme
import StrongAdditivity.CostTensorMap

/-! # The coupling estimate on tensor powers with the parties regrouped -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {E F G H : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
variable {ρ : State (A × B)} {σ : State (C × D)} {τ : State (E × F)} {ξ : State (G × H)}
  {a b : ℝ} (S : Scheme ρ τ a) (R : Scheme σ ξ b)

def Scheme.product : Scheme (pairProd ρ σ) (pairProd τ ξ) (a+b) := by
  let e := Equiv.prodProdProdComm A B C D
  let T := parallelMap e S.T R.T
  let Ω := (S.output.prod R.output).reindex (doubled e)
  refine ⟨T,parallel_cp _ _ _ S.cp R.cp,S.Φ.prod R.Φ,Increase.product (Φ := S.Φ) (Ψ := R.Φ) S.bound R.bound,
    Ω,?_,?_,?_,?_⟩
  · apply LocallySame.trans _ (together S.local_eq R.local_eq)
    exact ⟨Equiv.prodProdProdComm A C A C,Equiv.prodProdProdComm B D B D,State.ext rfl⟩
  · change parallelMap e S.T R.T
      ((relabelMap e (ρ.matrix.kronecker σ.matrix)).kronecker
        (relabelMap e (ρ.matrix.kronecker σ.matrix))) = _
    rw [parallel_apply]
    change relabelMap (e.prodCongr e)
      (interlace (S.T (ρ.prod ρ).matrix) (R.T (σ.prod σ).matrix)) = _
    rw [S.value,R.value]
    rfl
  · intro Z
    refine interlace_ext (P := (out _ _).comp (sendLeft (pairProd ρ σ) T))
      (Q := (S.Φ.prod R.Φ).map.comp (out _ _)) ?_ Z
    intro X Y
    change partialTraceB (partialTraceB (parallelMap e S.T R.T
      ((relabelMap e (X.kronecker Y)).kronecker (relabelMap e (ρ.matrix.kronecker σ.matrix))))) =
      (S.Φ.prod R.Φ).map (partialTraceB (interlace X Y))
    rw [parallel_apply,reindexed_left,interlace_left,interlace_left,Channel.prod_map_kronecker]
    change partialTraceB (interlace (partialTraceB (S.T (X.kronecker ρ.matrix)))
      (partialTraceB (R.T (Y.kronecker σ.matrix)))) = _
    rw [interlace_left,S.left,R.left]
  · intro Z
    refine interlace_ext (P := (out _ _).comp (sendRight (pairProd ρ σ) T))
      (Q := (S.Φ.prod R.Φ).map.comp (out _ _)) ?_ Z
    intro X Y
    change partialTraceB (partialTraceA (parallelMap e S.T R.T
      ((relabelMap e (ρ.matrix.kronecker σ.matrix)).kronecker (relabelMap e (X.kronecker Y))))) =
      (S.Φ.prod R.Φ).map (partialTraceB (interlace X Y))
    rw [parallel_apply,reindexed_right,interlace_right,interlace_left,Channel.prod_map_kronecker]
    change partialTraceB (interlace (partialTraceA (S.T (ρ.matrix.kronecker X)))
      (partialTraceA (R.T (σ.matrix.kronecker Y)))) = _
    rw [interlace_left,S.right,R.right]

/-- The input and the target are both tensor powers grouped by party. -/
theorem Scheme.power (S : Scheme ρ τ a) (n : ℕ) :
    Nonempty (Scheme (ρ.tensorPowerBipartite n) (τ.tensorPowerBipartite n) (n*a)) := by
  induction n with
  | zero =>
    rw [unitPair_zero,unitPair_zero,Nat.cast_zero,zero_mul]
    exact ⟨Scheme.base⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * a) a]
    exact ⟨S.product ih.some⟩

end MarginalCost

end StrongAdditivity
