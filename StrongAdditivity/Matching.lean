import StrongAdditivity.BlockCostLine

/-! # A row or column matching and its sum over unordered pairs -/

noncomputable section
namespace StrongAdditivity

structure Matching (I : Type) where
  mate : I → I
  flip : ∀ i, mate (mate i) = i
  ne : ∀ i, mate i ≠ i

namespace Matching

variable {I : Type} [Fintype I] (m : Matching I)

omit [Fintype I] in
theorem mate_eq {i j : I} : m.mate j = i ↔ j = m.mate i := by
  constructor
  · rintro rfl; exact (m.flip _).symm
  · rintro rfl; exact m.flip _

def total (f : I → ℝ) := (∑ i, f i) / 2

theorem total_change (i : I) (f g : I → ℝ)
    (hf : f (m.mate i) = f i) (hg : g (m.mate i) = g i)
    (h : ∀ j, j ≠ i → j ≠ m.mate i → g j = f j) :
    total g = total f + (g i - f i) := by
  classical
  have he (j) : g j = f j + (if j = i then g i - f i else 0) +
      (if j = m.mate i then g i - f i else 0) := by
    by_cases hj : j = i
    · subst j
      simp [(m.ne i).symm]
    by_cases hk : j = m.mate i
    · subst j
      simp [m.ne i,hf,hg]
    simp [hj,hk,h j hj hk]
  rw [total,total,Finset.sum_congr rfl (fun j _ => he j)]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  ring

def sumPairs {R : Type} (F : R → R → ℝ) (X : I → R) :=
  total (fun i => F (X i) (X (m.mate i)))

theorem sumPairs_change {R : Type} {F : R → R → ℝ} (hs : ∀ a b, F a b = F b a)
    (i : I) {X Y : I → R} (h : ∀ j, j ≠ i → Y j = X j) :
    m.sumPairs F Y = m.sumPairs F X +
      (F (Y i) (X (m.mate i)) - F (X i) (X (m.mate i))) := by
  rw [← h (m.mate i) (m.ne i)]
  have he : F (X i) (Y (m.mate i)) = F (X i) (X (m.mate i)) := by rw [h _ (m.ne i)]
  rw [he]
  apply total_change m
  · rw [m.flip,hs]
  · rw [m.flip,hs]
  · intro j h₁ h₂
    rw [h j h₁,h (m.mate j) (mt m.mate_eq.mp h₂)]

theorem sumPairs_le {R : Type} {F : R → R → ℝ} {X : I → R} (w : I → ℝ) {b : ℝ}
    (h : ∀ i j, F (X i) (X j) ≤ b * (w i + w j)) :
    m.sumPairs F X ≤ b * ∑ i, w i := by
  let e : Equiv.Perm I := ⟨m.mate,m.mate,m.flip,m.flip⟩
  have he : ∑ i, w (m.mate i) = ∑ i, w i := Equiv.sum_comp e w
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i (m.mate i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, he] at hl
  rw [sumPairs,total]
  linarith

end Matching
end StrongAdditivity
