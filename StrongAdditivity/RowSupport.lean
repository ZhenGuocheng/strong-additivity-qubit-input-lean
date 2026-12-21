import StrongAdditivity.ScaleScore
import StrongAdditivity.FlagRegular
import StrongAdditivity.CycleMatchings

/-! # Coefficient supports at the two alternating matchings -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E : Type} {m n : Matching I} {K : I → Matrix B E ℂ}

def RowSupport (m : Matching I) (K : I → Matrix B E ℂ) : Prop :=
  ∀ i j b e f, K i b e ≠ 0 → K j b f ≠ 0 → i = j ∨ m.mate i = j

def LinkedCost (m n : Matching I) (C : CMatrix I) : Prop :=
  ∀ i j, C i j ≠ 0 → (i = j ∨ m.mate i = j) ∧ (i = j ∨ n.mate i = j)

theorem RowSupport.flag [DecidableEq I] (h : RowSupport m K) (a : ℝ) :
    RowSupport m (flagged a K) := by
  intro i j b e f hi hj
  exact h i j b.2 e.2 f.2
    (fun he => hi (by simp [flagged,he])) (fun he => hj (by simp [flagged,he]))

theorem RowSupport.pair (m : Matching (Fin 2)) (K : Fin 2 → Matrix B E ℂ) :
    RowSupport m K := by
  intro i j _ _ _ _ _
  have hn := m.ne i
  revert hn
  generalize m.mate i = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem RowSupport.link [DecidableEq I] (m : Matching I) (i : I) (t : ℝ) :
    RowSupport m (rowLink i (m.mate i) t) := by
  have hl (k : I) (x : Unit) (b : Bool)
      (h : rowLink i (m.mate i) t k x b ≠ 0) : k = i ∨ k = m.mate i := by
    by_contra! hh
    simp [rowLink,hh.1,hh.2] at h
  intro k l x b c hk hl'
  rcases hl k x b hk with rfl|he
  · exact (hl l x c hl').imp Eq.symm Eq.symm
  subst k
  rw [m.flip]
  exact ((hl l x c hl').imp Eq.symm Eq.symm).symm

theorem RowSupport.link_adj [DecidableEq I] (m n : Matching I) (i : I) (t : ℝ) :
    RowSupport n (adjBlocks (rowLink i (m.mate i) t)) := by
  intro k l b x y hk hl
  left
  cases b
  · have h (j : I) (z : Unit) (hj : adjBlocks (rowLink i (m.mate i) t) j false z ≠ 0) :
        j = i := by
      by_contra he
      simp [adjBlocks,rowLink,he] at hj
    exact (h _ _ hk).trans (h _ _ hl).symm
  · have h (j : I) (z : Unit) (hj : adjBlocks (rowLink i (m.mate i) t) j true z ≠ 0) :
        j = m.mate i := by
      by_contra he
      simp [adjBlocks,rowLink,he] at hj
    exact (h _ _ hk).trans (h _ _ hl).symm

end StrongAdditivity
