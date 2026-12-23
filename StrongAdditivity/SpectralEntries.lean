import StrongAdditivity.RealCoordinates
import StrongAdditivity.ResolventScalars

/-! # Entrywise integration and orthogonal conjugation -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

variable {s : Set ℝ} {f : ℝ → ℝ} {a : ℝ} {F : ℝ → RMat}

def Integrates (s : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntegrableOn f s ∧ (∫ t in s, f t) = a

theorem Integrates.left (h : Integrates s f a) (c : ℝ) :
    Integrates s (fun t => c * f t) (c * a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem Integrates.right (h : Integrates s f a) (c : ℝ) :
    Integrates s (fun t => f t * c) (a * c) :=
  ⟨h.1.mul_const _,by rw [integral_mul_const,h.2]⟩

theorem Integrates.sum {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Integrates s (u i) (v i)) :
    Integrates s (fun t => ∑ i, u i t) (∑ i, v i) := by
  have hi (i : ι) (_ : i ∈ Finset.univ) := (h i).1
  exact ⟨integrable_finsetSum _ hi,by rw [integral_finsetSum _ hi]; simp only [fun i => (h i).2]⟩

theorem Integrates.diag (h : Integrates s f a) (i j : Fin 3) :
    Integrates s (fun t => if i = j then f t else 0) (if i = j then a else 0) := by
  by_cases he : i = j
  · simp only [he,↓reduceIte]; exact h
  simp only [he,↓reduceIte]
  exact ⟨integrableOn_zero,by simp⟩

/-- Entrywise integration in any fixed real basis. -/
def Entries (s : Set ℝ) (F : ℝ → RMat) (X : RMat) :=
  ∀ i j, Integrates s (fun t => F t i j) (X i j)

theorem Entries.out (h : Entries s F X) (U : OBasis) :
    Entries s (fun t => outside U (F t)) (outside U X) := by
  intro i j
  simp only [outside,Matrix.mul_apply]
  exact Integrates.sum fun k =>
    (Integrates.sum fun l => (h l k).left ((U : RMat) i l)).right ((U : RMat)ᵀ k j)

theorem Entries.of_inside (h : Entries s (fun t => inside U (F t)) (inside U X)) :
    Entries s F X := by
  simpa only [outside_inside] using h.out U

end Six

end StrongAdditivity
