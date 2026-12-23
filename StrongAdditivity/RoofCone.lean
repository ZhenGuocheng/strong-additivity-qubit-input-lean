import StrongAdditivity.Roof
import StrongAdditivity.PerspectiveCone

/-! # The epigraph of the homogeneous convex roof -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped ComplexOrder MatrixOrder
variable {A : Type} [Fintype A] [DecidableEq A] {ρ : State A} {X : CMatrix A}
open Set

def selfPart : CMatrix A →ₗ[ℝ] CMatrix A where
  toFun M := (2:ℝ)⁻¹ • (M + Mᴴ)
  map_add' M N := by
    rw [Matrix.conjTranspose_add,add_add_add_comm,smul_add]
  map_smul' r M := by
    rw [Matrix.conjTranspose_smul,star_trivial,← smul_add,smul_comm]
    rfl

omit [Fintype A] [DecidableEq A] in
theorem selfPart_herm (X : CMatrix A) : (selfPart X).IsHermitian := by
  change ((2:ℝ)⁻¹ • (X+Xᴴ))ᴴ = _
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,add_comm]
  rfl

theorem selfPart_state (ρ : State A) : selfPart ρ.matrix = ρ.matrix := by
  change (2:ℝ)⁻¹ • (ρ.matrix + ρ.matrixᴴ) = _
  rw [ρ.pos.isHermitian.eq,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

def traceRe : CMatrix A →ₗ[ℝ] ℝ where
  toFun X := X.trace.re
  map_add' X Y := by rw [Matrix.trace_add,Complex.add_re]
  map_smul' r X := by rw [Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

theorem traceRe_state (ρ : State A) : traceRe ρ.matrix = 1 := by
  change ρ.matrix.trace.re = 1
  rw [ρ.trace_eq_one,Complex.one_re]

theorem hull_state {g : PureVector A → ℝ} {p : CMatrix A × ℝ} (hp : p ∈ graphHull g) :
    ∃ ρ : State A, ρ.matrix = p.1 := by
  obtain ⟨J,_,w,x,_,_,he⟩ := exists_sum_of_mem_hull hp
  refine ⟨w.mix (fun j => (x j).state),?_⟩
  rw [Law.mix_matrix]
  change ∑ j, (w j • (x j).state.matrix,w j * g (x j)) = p at he
  rw [← prod_mk_sum] at he
  exact congrArg Prod.fst he

def roofCone (g : PureVector A → ℝ) (σ : State A) : PointedCone ℝ (CMatrix A × ℝ) :=
  perspective selfPart (s := graphHull g) (convex_convexHull ℝ _) (by
    obtain ⟨r,hr⟩ := costs_nonempty g σ
    exact ⟨(σ.matrix,r),hr⟩)

end StrongAdditivity
