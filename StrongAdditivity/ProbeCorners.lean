import StrongAdditivity.ProbeSquare
import StrongAdditivity.LabelIsometry

/-! # Two-by-two block operations on the doubled probe output -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}

def tile (b e : Bool) (Z : CMatrix (Bool × A)) : CMatrix A :=
  Z.submatrix (fun i => (b,i)) (fun j => (e,j))

omit [Fintype A] [DecidableEq A] in
theorem tile_ext (h : ∀ b e, tile b e X = tile b e Y) : X = Y := by
  ext ⟨b,i⟩ ⟨e,j⟩
  exact congrFun (congrFun (h b e) i) j

omit [Fintype A] [DecidableEq A] in
@[simp] theorem tile_add (b e : Bool) (X Y : CMatrix (Bool × A)) :
    tile b e (X+Y) = tile b e X + tile b e Y := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem tile_sub (b e : Bool) (X Y : CMatrix (Bool × A)) :
    tile b e (X-Y) = tile b e X - tile b e Y := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem tile_smul (b e : Bool) (r : ℝ) (X : CMatrix (Bool × A)) :
    tile b e (r • X) = r • tile b e X := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem tile_adj (b e : Bool) (X : CMatrix (Bool × A)) :
    tile b e Xᴴ = (tile e b X)ᴴ := rfl

omit [Fintype A] [DecidableEq A] in
theorem tile_label (b e : Bool) (f : Bool → CMatrix A) :
    tile b e (labelOp f) = if b = e then f b else 0 := by
  ext i j
  by_cases h : b = e <;> simp [tile,labelOp,h]

omit [DecidableEq A] in
theorem tile_mul (b e : Bool) (X Y : CMatrix (Bool × A)) :
    tile b e (X*Y) =
      tile b false X * tile false e Y + tile b true X * tile true e Y := by
  ext i j
  simp only [tile,Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_bool,Matrix.add_apply]
  rw [add_comm]

omit [DecidableEq A] in
theorem tile_left (b e : Bool) (f : Bool → CMatrix A) (Y : CMatrix (Bool × A)) :
    tile b e (labelOp f * Y) = f b * tile b e Y := by
  cases b <;> simp [tile_mul,tile_label]

omit [DecidableEq A] in
theorem tile_right (b e : Bool) (f : Bool → CMatrix A) (Y : CMatrix (Bool × A)) :
    tile b e (Y * labelOp f) = tile b e Y * f e := by
  cases e <;> simp [tile_mul,tile_label]

omit [DecidableEq A] in
theorem tile_hs (b e : Bool) (X : CMatrix (Bool × A)) : HS (tile b e X) ≤ HS X := by
  apply le_of_sq_le_sq _ (HS_nonneg _)
  rw [HS_sq,HS_sq,hsSq_sum,hsSq_sum,Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun a => ∑ i : A, ∑ y : Bool × A, Complex.normSq (X (a,i) y))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _) (Finset.mem_univ b))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a => ∑ j, Complex.normSq (X (b,i) (a,j)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ e)

end StrongAdditivity.IntegralProbe
