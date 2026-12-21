import StrongAdditivity.StarTag
import StrongAdditivity.CornerProduct

/-! # Encoding a one-row and one-column vector in three positions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def cornerVector (u : PureVector B) (v : PureVector E) (m : B → ℂ) (s : E → ℂ) (a : ℂ) :
    Tri × (B × E) → ℂ :=
  fun p => ![m p.2.1 * v.amp p.2.2, a * (u.amp p.2.1 * v.amp p.2.2),
    u.amp p.2.1 * s p.2.2] p.1

theorem cornerVector_product (u : PureVector B) (v : PureVector E) (m : B → ℂ)
    (s : E → ℂ) (a : ℂ) : CornerProduct (cornerVector u v m s a) := by
  let : Nonempty B := u.state.nonempty
  let : Nonempty E := v.state.nonempty
  refine ⟨![u,normalized m,u], ![v,normalized s,v],
    ![(√(mass m) : ℂ),a,(√(mass s) : ℂ)], ?_⟩
  intro i b e
  fin_cases i
  · change m b * v.amp e = (√(mass m) : ℂ) * ((normalized m).amp b * v.amp e)
    have he : (√(mass m) : ℂ) * (normalized m).amp b = m b :=
      congrFun (sqrt_smul_normalized m) b
    rw [← mul_assoc, he]
  · change a * (u.amp b * v.amp e) = a * (u.amp b * v.amp e)
    rfl
  · change u.amp b * s e = (√(mass s) : ℂ) * (u.amp b * (normalized s).amp e)
    have he : (√(mass s) : ℂ) * (normalized s).amp e = s e :=
      congrFun (sqrt_smul_normalized s) e
    rw [mul_left_comm, he]

theorem prod_apply_pair {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (L : ReferenceIsometry B A) (R : ReferenceIsometry E C)
    (u m : B → ℂ) (s v : E → ℂ) {x : B × E → ℂ}
    (h : ∀ i j, x (i,j) = u i * s j + m i * v j) (i : A) (j : C) :
    ((L.prod R).matrix *ᵥ x) (i,j) =
      (L.matrix *ᵥ u) i * (R.matrix *ᵥ s) j + (L.matrix *ᵥ m) i * (R.matrix *ᵥ v) j := by
  simp only [ReferenceIsometry.prod, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker, Matrix.kroneckerMap_apply, h, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem encode_cross (u : PureVector B) (v : PureVector E) (m : B → ℂ)
    (s : E → ℂ) {x : B × E → ℂ}
    (h : ∀ i j, x (i,j) = u.amp i * s j + m i * v.amp j) :
    ∃ y : Tri × (B × E) → ℂ, CornerProduct y ∧ (register corner.frame B E).matrix *ᵥ y =
      ((tag u 0 (by decide)).prod (tag v 2 (by decide))).matrix *ᵥ x := by
  let a := -(parallelPart u m + parallelPart v s)
  let y := cornerVector u v (normalPart u m) (normalPart v s) a
  refine ⟨y, cornerVector_product .., ?_⟩
  funext p
  rcases p with ⟨⟨i,b⟩,j,e⟩
  rw [register_apply, prod_apply_pair _ _ u.amp m s v.amp h, tag_self, tag_self,
    tag_apply, tag_apply]
  simp only [corner_entry, Tri, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    norm_num [y, cornerVector, a, cornerSign, cornerPos, cornerSlot, position, cornerBit,
      orientation, Tri]
  all_goals ring

end StrongAdditivity
