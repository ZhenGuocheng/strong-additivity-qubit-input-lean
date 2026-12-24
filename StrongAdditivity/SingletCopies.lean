import StrongAdditivity.SourceTensor
import QIT.Nonlocality.TwoQubit

/-! # The tensor product of the physical singlet inputs -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem mixed_product (A B : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] :
    (State.maximallyMixed A).prod (State.maximallyMixed B) =
      State.maximallyMixed (A × B) := by
  apply State.ext
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a = c
  · subst c
    by_cases k : b = d
    · subst d
      simp [State.prod,State.maximallyMixed,Fintype.card_prod,mul_comm]
    simp [State.prod,State.maximallyMixed,k]
  simp [State.prod,State.maximallyMixed,Matrix.one_apply,h]

/-- The input is a tensor product of actual two-qubit singlets with
the two parties' registers grouped by side. -/
def singlets : (m : ℕ) → PureVector (TensorPower Bool m × TensorPower Bool m)
  := Nat.rec (motive := fun m => PureVector (TensorPower Bool m × TensorPower Bool m))
    (basisKet (PUnit.unit,PUnit.unit)) (fun _ z => joinKet TwoQubit.singletPureVector z)

theorem singlets_succ (m : ℕ) :
    singlets (m+1) = joinKet TwoQubit.singletPureVector (singlets m) := rfl

private theorem trivial_state {R : Type} [Fintype R] [DecidableEq R] [Unique R]
    (ρ σ : State R) : ρ = σ := by
  apply State.ext
  ext i j
  rw [Unique.eq_default i,Unique.eq_default j]
  simpa [Matrix.trace] using ρ.trace_eq_one.trans σ.trace_eq_one.symm

theorem singlets_state (m : ℕ) :
    (singlets m).state = TwoQubit.singletPureVector.state.tensorPowerBipartite m := by
  induction m with
  | zero =>
    rw [unitPair_zero]
    let : Unique (PUnit.{1} × PUnit.{1}) := ⟨⟨(PUnit.unit,PUnit.unit)⟩,fun _ => rfl⟩
    exact trivial_state (R := PUnit.{1} × PUnit.{1}) _ _
  | succ m ih =>
    rw [power_succ]
    change (joinKet TwoQubit.singletPureVector (singlets m)).state =
      pairProd _ _
    rw [join_state,ih]

theorem right_product (ρ : State (A × B)) (σ : State (C × D)) :
    (pairProd ρ σ).marginalB = ρ.marginalB.prod σ.marginalB := by
  apply State.ext
  ext i j
  simp [pairProd,groupPairs,State.prod,State.marginalB_matrix,partialTraceA,
    Equiv.prodProdProdComm,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem singlets_right (m : ℕ) :
    (singlets m).state.marginalB =
      @State.maximallyMixed (TensorPower Bool m) _ _ (singlets m).state.marginalB.nonempty := by
  induction m with
  | zero =>
    exact trivial_state (R := PUnit.{1}) _ _
  | succ m ih =>
    let : Nonempty (TensorPower Bool m) := (singlets m).state.marginalB.nonempty
    have h := mixed_product Bool (TensorPower Bool m)
    change (joinKet TwoQubit.singletPureVector (singlets m)).state.marginalB =
      State.maximallyMixed (Bool × TensorPower Bool m)
    rw [join_state,right_product,TwoQubit.singletPureVector_marginalB,ih]
    exact h

end Preparation

end StrongAdditivity
