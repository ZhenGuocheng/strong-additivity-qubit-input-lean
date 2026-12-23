import StrongAdditivity.MovingColumns
import StrongAdditivity.Gain

/-! # Matching the cyclic real columns with the six positions -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def low (i : Fin 3) : Slot := (i+1,false)
def high (i : Fin 3) : Slot := (i,true)

theorem sum_columns (f : Slot → ℝ) :
    (∑ s, f s) = ∑ i, (f (low i) + f (high i)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,Fin.sum_univ_three,low,high]
  norm_num
  ring

def xRoot (p : Slot → ℝ) (i : Fin 3) := √(p (low i))
def yRoot (p : Slot → ℝ) (i : Fin 3) := √(p (high i))

variable {p : Slot → ℝ}

theorem xpos (hp : ∀ s, 0 < p s) (i) : 0 < xRoot p i := Real.sqrt_pos.mpr (hp _)
theorem ypos (hp : ∀ s, 0 < p s) (i) : 0 < yRoot p i := Real.sqrt_pos.mpr (hp _)

theorem signed_columns (p : Slot → ℝ) :
    signedArray p = toC (columns (xRoot p) (yRoot p)) := by
  ext i j
  revert i j
  apply six_induction
  · intro i
    rw [signedArray,signedReal,six_off]
    fin_cases i <;> norm_num [columns]
  · rintro ⟨i,b⟩
    rw [signedArray,signedReal,six_on]
    fin_cases i <;> cases b <;>
      norm_num [orientation,position,columns,xRoot,yRoot,low,high]

theorem gram_signed (p : Slot → ℝ) (ε : ℝ) :
    regGram ε (signedArray p) = toC (gram (xRoot p) (yRoot p) ε) := by
  rw [regGram,signed_columns,gram_real]

end Six

end StrongAdditivity
