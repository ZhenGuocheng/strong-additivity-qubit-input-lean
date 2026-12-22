import StrongAdditivity.AdmissibleProbe

/-! # Two nonzero label matrices on an ordered link -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I : Type} [DecidableEq I] {i k : I} {X Z : CMatrix Bool} {x y : ℝ}

def slots (i k : I) (X Z : CMatrix Bool) (l : I) :=
  (if l = i then X else 0) + (if l = k then Z else 0)

def charges (i k : I) (x y : ℝ) (l : I) :=
  (if l = i then x else 0) + (if l = k then y else 0)

theorem slots_left (h : i ≠ k) : slots i k X Z i = X := by simp [slots,h]
theorem slots_right (h : i ≠ k) : slots i k X Z k = Z := by simp [slots,h.symm]

theorem slots_zero {l : I} (hi : l ≠ i) (hk : l ≠ k) : slots i k X Z l = 0 := by
  simp [slots,hi,hk]

theorem slots_inner (h : i ≠ k) (hx : hsInner X X = x) (hy : hsInner Z Z = y)
    (ho : hsInner X Z = 0) : OrthogonalMap (slots i k X Z) (charges i k x y) := by
  have hz : hsInner Z X = 0 := by rw [← hsInner_conj,ho,star_zero]
  intro l m
  by_cases hl : l = i
  · subst l
    by_cases hm : m = i
    · subst m; simp [slots_left h,charges,h,hx]
    by_cases hn : m = k
    · subst m; simp [slots_left h,slots_right h,h,ho]
    simp [slots_zero hm hn,Ne.symm hm,hsInner]
  by_cases hl' : l = k
  · subst l
    by_cases hm : m = i
    · subst m; simp [slots_left h,slots_right h,h.symm,hz]
    by_cases hn : m = k
    · subst m; simp [slots_right h,charges,h.symm,hy]
    simp [slots_zero hm hn,Ne.symm hn,hsInner]
  simp [slots_zero hl hl',charges,hl,hl',hsInner]

theorem charges_le (h : i ≠ k) (hx : x ≤ 1) (hy : y ≤ 1) (l : I) :
    charges i k x y l ≤ 1 := by
  by_cases hi : l = i
  · subst l; simpa [charges,h] using hx
  by_cases hk : l = k
  · subst l; simpa [charges,h.symm] using hy
  simp [charges,hi,hk]

theorem support (m : Matching I) (i : I) (X Z : CMatrix Bool) :
    RowSupport m (slots i (m.mate i) X Z) := by
  have hl {l : I} {b e : Bool} (h : slots i (m.mate i) X Z l b e ≠ 0) :
      l = i ∨ l = m.mate i := by
    by_contra! he
    exact h (by rw [slots_zero he.1 he.2]; rfl)
  intro l n b e f h h'
  rcases hl h with h|h
  · subst l
    exact (hl h').imp Eq.symm Eq.symm
  · subst l
    rw [m.flip]
    exact ((hl h').imp Eq.symm Eq.symm).symm

theorem adj_slots (i k : I) (X Z : CMatrix Bool) :
    adjBlocks (slots i k X Z) = slots i k Xᴴ Zᴴ := by
  funext l
  simp [adjBlocks,slots,apply_ite Matrix.conjTranspose]

theorem single_support (m : Matching I) (h : i ≠ k)
    (hX : ∀ e, X true e = 0) (hZ : ∀ e, Z false e = 0) :
    RowSupport m (slots i k X Z) := by
  have hl {l : I} {b e : Bool} (hh : slots i k X Z l b e ≠ 0) :
      l = if b then k else i := by
    by_cases hi : l = i
    · subst l; cases b
      · rfl
      exact False.elim (hh (by rw [slots_left h,hX]))
    by_cases hk : l = k
    · subst l; cases b
      · exact False.elim (hh (by rw [slots_right h,hZ]))
      rfl
    exact False.elim (hh (by rw [slots_zero hi hk]; rfl))
  exact fun _ _ _ _ _ hx hz => Or.inl ((hl hx).trans (hl hz).symm)

theorem combine_slots [Fintype I] {D F : Type} (i k : I) (X Z : CMatrix Bool)
    (Y : I → Matrix D F ℂ) :
    combine (slots i k X Z) Y = X ⊗ₖ Y i + Z ⊗ₖ Y k := by
  ext b e
  have he (l j : I) (M : CMatrix Bool) :
      (if l = j then M else 0) b.1 e.1 = if l = j then M b.1 e.1 else 0 := by
    split <;> rfl
  simp [combine_tensor,Matrix.sum_apply,slots,Matrix.add_apply,he,add_mul,
    Finset.sum_add_distrib,ite_mul]

end StrongAdditivity.IntegralProbe
