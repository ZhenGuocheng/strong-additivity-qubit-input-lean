import StrongAdditivity.Regulation
import StrongAdditivity.Cycle

/-! # The two matchings in each of the two scalar comparisons -/

noncomputable section
namespace StrongAdditivity

def twoMatch : Matching (Fin 2) where
  mate i := i + 1
  flip := by decide
  ne := by decide

def sixRow : Matching Slot where
  mate s := (s.1 + if s.2 then 2 else 1, !s.2)
  flip := by decide
  ne := by decide

def sixCol : Matching Slot where
  mate s := (s.1 + if s.2 then 1 else 2, !s.2)
  flip := by decide
  ne := by decide

theorem sixRow_eq : ∀ i j : Slot, (position i).1 = (position j).1 ↔ i = j ∨ sixRow.mate i = j :=
  by decide

theorem sixCol_eq : ∀ i j : Slot, (position i).2 = (position j).2 ↔ i = j ∨ sixCol.mate i = j :=
  by decide

def cycleReg {I : Type} (row col : Matching I) : Regulation I where
  row := row
  col := col
  p := 3/4
  q := 999/1000
  ε := 1
  narrow := by norm_num
  small := by norm_num
  weight := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  decay := by norm_num
  pos := by norm_num

theorem cycle_gap {I : Type} (row col : Matching I) :
    (cycleReg row col).p < (cycleReg row col).q^128 := by
  change (3:ℝ)/4 < (999/1000)^128
  norm_num

end StrongAdditivity
