import StrongAdditivity.CornerFrame

/-! # Separating a distinguished local line from its orthogonal complement -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def tagBlock (u : PureVector A) (a i : Tri) : CMatrix A :=
  if i = a then u.state.matrix else if i = 1 then 1 - u.state.matrix else 0

theorem tagBlock_sum (u : PureVector A) {a : Tri} (ha : a ≠ 1) :
    ∑ i, (tagBlock u a i)ᴴ * tagBlock u a i = 1 := by
  have h (i : Tri) : (tagBlock u a i)ᴴ * tagBlock u a i =
      (if i = a then u.state.matrix else 0) + (if i = 1 then 1 - u.state.matrix else 0) := by
    by_cases he : i = a
    · subst i
      simp [-PureVector.state_matrix, tagBlock, ha, u.state.pos.isHermitian.eq, u.state_matrix_mul_self]
    by_cases hf : i = 1
    · subst i
      simp [-PureVector.state_matrix, tagBlock, he, Matrix.mul_sub, Matrix.sub_mul, u.state.pos.isHermitian.eq,
        u.state_matrix_mul_self]
    simp [-PureVector.state_matrix, tagBlock, he, hf]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

def tag (u : PureVector A) (a : Tri) (ha : a ≠ 1) : ReferenceIsometry A (Tri × A) where
  matrix := Matrix.of fun p i => tagBlock u a p.1 p.2 i
  isometry := by
    ext i j
    have h := congrArg (fun X : CMatrix A => X i j) (tagBlock_sum u ha)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Fintype.sum_prod_type, Matrix.of_apply] using h

def parallelPart (u : PureVector A) (x : A → ℂ) := star u.amp ⬝ᵥ x

def normalPart (u : PureVector A) (x : A → ℂ) := x - parallelPart u x • u.amp

theorem tag_apply (u : PureVector A) {a : Tri} (ha : a ≠ 1) (x : A → ℂ) (i : Tri) (k : A) :
    ((tag u a ha).matrix *ᵥ x) (i,k) =
      if i = a then parallelPart u x * u.amp k else if i = 1 then normalPart u x k else 0 := by
  change (tagBlock u a i *ᵥ x) k = _
  unfold tagBlock
  split_ifs <;> simp [-PureVector.state_matrix, projector_apply, Matrix.sub_mulVec, normalPart, parallelPart]

theorem tag_self (u : PureVector A) {a : Tri} (ha : a ≠ 1) (i : Tri) (k : A) :
    ((tag u a ha).matrix *ᵥ u.amp) (i,k) = if i = a then u.amp k else 0 := by
  rw [tag_apply]
  simp [parallelPart, normalPart, ket_norm]

end StrongAdditivity
