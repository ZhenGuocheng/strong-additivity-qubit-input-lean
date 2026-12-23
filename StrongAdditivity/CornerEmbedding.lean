import StrongAdditivity.InjectiveMeasurement
import StrongAdditivity.CornerFrame

/-! # A two-row presentation of the three-entry corner -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Corner

def cell : Tri → Fin 2 × Tri := ![(1,2),(0,2),(0,1)]

theorem injective : Function.Injective cell := by unfold Function.Injective; decide

def row : ReferenceIsometry (Fin 2) Tri where
  matrix := !![1,0; 0,-1; 0,0]
  isometry := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three,Matrix.one_apply]

def col : ReferenceIsometry Tri Tri :=
  phaseIso (fun j : Tri => if j = 2 then -1 else 1) (by intro j; split <;> simp)

def sparse := Injection.iso cell injective

theorem sparse_entry (a : Tri × Tri) (i : Tri) :
    ((row.prod col).comp sparse).matrix a i =
      row.matrix a.1 (cell i).1 * col.matrix a.2 (cell i).2 := by
  change (∑ k : Fin 2 × Tri, (row.prod col).matrix a k *
    (if k = cell i then (1:ℂ) else 0)) = _
  simp only [mul_ite, mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem decompose : corner.frame = (row.prod col).comp sparse := by
  suffices h : corner.frame.matrix = ((row.prod col).comp sparse).matrix by
    have he : ∀ V W : ReferenceIsometry Tri (Tri × Tri), V.matrix = W.matrix → V = W := by
      rintro ⟨V,hv⟩ ⟨W,hw⟩ h
      congr
    exact he _ _ h
  ext ⟨i,j⟩ k
  rw [corner_entry,sparse_entry]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [row,col,cell,cornerPos,cornerSign,cornerSlot,cornerBit,orientation,
      position,phaseIso,Matrix.diagonal_apply]

end Corner

end StrongAdditivity
