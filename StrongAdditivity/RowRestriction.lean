import StrongAdditivity.RowLink
import StrongAdditivity.LabelAction

/-! # Extracting a block from an unweighted horizontal pair -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

abbrev LinkMatrix (A : Type) := Matrix (Unit × A) (Bool × A) ℂ

def linkBlock (b : Bool) (V : LinkMatrix A) : CMatrix A :=
  V.submatrix (fun i => ((),i)) (fun j => (b,j))

omit [DecidableEq A] in
theorem HS_linkBlock (b : Bool) (V : LinkMatrix A) : HS (linkBlock b V) ≤ HS V := by
  apply le_of_sq_le_sq _ (HS_nonneg _)
  rw [HS_sq,HS_sq,hsSq_sum,hsSq_sum,Fintype.sum_prod_type,Fintype.sum_unique (ι := Unit)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun c => ∑ j, Complex.normSq (V ((),i) (c,j)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ b)

omit [Fintype A] [DecidableEq A] in
theorem linkBlock_sub (b : Bool) (V W : LinkMatrix A) :
    linkBlock b (V - W) = linkBlock b V - linkBlock b W := rfl

omit [DecidableEq A] in
theorem linkBlock_mul (b : Bool) (H : CMatrix A) (V : LinkMatrix A) :
    linkBlock b (((1 : CMatrix Unit) ⊗ₖ H) * V) = H * linkBlock b V := by
  ext i j
  simp [linkBlock,Matrix.mul_apply,Fintype.sum_prod_type]

omit [DecidableEq A] in
theorem linkBlock_label (b : Bool) (H : CMatrix A) (V : LinkMatrix A) :
    linkBlock b (labelOp (fun _ : Unit => H) * V) = H * linkBlock b V := by
  ext i j
  exact labelOp_apply (fun _ : Unit => H) V () i (b,j)

omit [Fintype A] [DecidableEq A] in
theorem linkBlock_combine (b : Bool) (i k : I) (Y : I → CMatrix A) :
    linkBlock b (combine (rowLink i k 1) Y) = Y (if b then k else i) := by
  ext x y
  change combine (rowLink i k 1) Y ((),x) (b,y) = _
  cases b <;> simp [rowLink_left,rowLink_right]

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem rowLink_respects {i k : I} {N : I → CMatrix A} (h : N k = N i) :
    Respects (rowLink i k 1) N (fun _ => N i) := by
  intro l _ b he
  cases b
  · by_cases hl : l = i
    · rw [hl]
    · simp [rowLink,hl] at he
  · by_cases hl : l = k
    · rw [hl,h]
    · simp [rowLink,hl] at he

end StrongAdditivity
