import StrongAdditivity.ColumnScaling

/-! # Representing the statistics of a face with at most two active weights -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]

omit [Fintype J] in
theorem pair_entries (Y : J → Block A B) (s : Finset J) (hs : s.card ≤ 2) :
    ∃ P : Bit → Block A B, entry (P 0) + entry (P 1) = ∑ j ∈ s, entry (Y j) := by
  classical
  have h : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases h with h|h|h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨fun _ => 0,by simp [entry_zero]⟩
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    exact ⟨![Y j,0],by simp [hj,entry_zero]⟩
  · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp h
    exact ⟨![Y i,Y j],by simp [he,hij]⟩

theorem two_entries (Y : J → Block A B) {w : J → ℝ} (hw : 0 ≤ w)
    (s : Finset J) (hs : s.card ≤ 2) (hz : ∀ j, j ∉ s → w j = 0) :
    ∃ P : Bit → Block A B,
      entry (P 0) + entry (P 1) = (matrixStat Y w,qubitStat Y w,cellStat Y w) := by
  obtain ⟨P,hP⟩ := pair_entries (fun j => √(w j) • Y j) s hs
  refine ⟨P,hP.trans (Eq.trans ?_ (sum_entries Y hw))⟩
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [hz i hi,entry_zero]

theorem omit_zero (Y : J → Block A B) {w : J → ℝ} (hw : 0 ≤ w)
    {j : J} (hj : w j = 0) [Fintype {i // i ≠ j}] :
    defect (fun i : {i // i ≠ j} => Y i) (fun i => w i) = defect Y w := by
  classical
  let f := fun i => entry (√(w i) • Y i)
  have h0 : f j = 0 := by simp [f,hj,entry_zero]
  have he : (∑ i : {i // i ≠ j}, f i) = ∑ i, f i := by
    apply Fintype.sum_of_injective (fun i : {i // i ≠ j} => i.val)
      Subtype.val_injective
    · intro i hi
      have hi' : i = j := by
        by_contra hn
        exact hi ⟨⟨i,hn⟩,rfl⟩
      rwa [hi']
    · intro i
      rfl
  have hs := (sum_entries (fun i : {i // i ≠ j} => Y i)
    (w := fun i => w i) (fun i => hw i)).symm.trans (he.trans (sum_entries Y hw))
  simp only [Prod.mk.injEq] at hs
  rw [defect,defect,hs.1,hs.2.1,hs.2.2]

end StrongAdditivity.Columns
