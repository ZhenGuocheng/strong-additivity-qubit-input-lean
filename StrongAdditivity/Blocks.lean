import StrongAdditivity.Scalar
import StrongAdditivity.XLogX

/-!
# Rectangular blocks, the Gram matrix and the Hermitian cost

The matrix entries below fix the order of both conjugations. The Hilbert–
Schmidt inner product is linear in its second argument.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def columns (V : ReferenceIsometry I (B × E)) (i : I) : Matrix B E ℂ :=
  Matrix.of fun b e => V.matrix (b,e) i

def blocks (y : PureVector (I × (D × F))) (i : I) : Matrix D F ℂ := coeff (slice y i)

def hsInner (X Y : Matrix D F ℂ) : ℂ := (Xᴴ * Y).trace

omit [DecidableEq D] [DecidableEq F] in
theorem hsInner_apply (X Y : Matrix D F ℂ) :
    hsInner X Y = ∑ a, ∑ b, star (X a b) * Y a b := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem columns_orthonormal (V : ReferenceIsometry I (B × E)) (i j : I) :
    hsInner (columns V i) (columns V j) = (1 : CMatrix I) i j := by
  have he := congrArg (fun M : CMatrix I => M i j) V.isometry
  simpa only [hsInner_apply, columns, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type] using he

def isometryOfFrame (K : I → Matrix B E ℂ)
    (h : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix I) i j) :
    ReferenceIsometry I (B × E) where
  matrix := Matrix.of fun p i => K i p.1 p.2
  isometry := by
    ext i j
    simpa only [hsInner_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type] using h i j

theorem block_gram (y : PureVector (I × (D × F))) (i j : I) :
    y.state.marginalA.matrix i j = hsInner (blocks y j) (blocks y i) := by
  simp only [hsInner_apply, State.marginalA_matrix, partialTraceB,
    PureVector.state_matrix_apply, Fintype.sum_prod_type, blocks, coeff, slice, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem block_weight (y : PureVector (I × (D × F))) (i : I) :
    (hsInner (blocks y i) (blocks y i)).re = outcome y i := by
  rw [← block_gram, outcome_eq_diag]

/-- Squared Hilbert–Schmidt norm of an entire tuple. -/
def tupleMass (Y : I → Matrix D F ℂ) := ∑ i, (hsInner (Y i) (Y i)).re

theorem blocks_unit (y : PureVector (I × (D × F))) : tupleMass (blocks y) = 1 := by
  simp_rw [tupleMass, block_weight]
  exact (outcome y).sum

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem trace_ket_real {A : Type} [Fintype A] (v : A → ℂ) :
    (rankOneMatrix v).trace = (mass v : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [Matrix.trace, Complex.mul_im, mul_comm]

def pack (Y : I → Matrix D F ℂ) (h : tupleMass Y = 1) : PureVector (I × (D × F)) where
  amp p := Y p.1 p.2.1 p.2.2
  trace_rankOne_eq_one := by
    rw [trace_ket_real, ← Complex.ofReal_one, Complex.ofReal_inj]
    simp only [tupleMass, hsInner_apply, Complex.re_sum] at h
    simpa only [mass, Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, Fintype.sum_prod_type,
      Complex.re_sum, mul_comm] using h

@[simp] theorem blocks_pack (Y : I → Matrix D F ℂ) (h : tupleMass Y = 1) :
    blocks (pack Y h) = Y := rfl

def blockCost (C : CMatrix I) (Y : I → Matrix D F ℂ) :=
  ∑ i, ∑ j, C i j * hsInner (Y i) (Y j)

theorem blockCost_trace (C : CMatrix I) (y : PureVector (I × (D × F))) :
    blockCost C (blocks y) = (C * y.state.marginalA.matrix).trace := by
  simp only [blockCost, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, block_gram]

theorem blockCost_real {C : CMatrix I} (hc : C.IsHermitian) (y : PureVector (I × (D × F))) :
    blockCost C (blocks y) = (charge C y.state.marginalA.matrix : ℂ) := by
  let M := y.state.marginalA.matrix
  have he : star (C * M).trace = (C * M).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hc.eq,
      y.state.marginalA.pos.isHermitian.eq, Matrix.trace_mul_comm]
  rw [blockCost_trace]
  exact (Complex.conj_eq_iff_re.mp he).symm

def combine (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) : Matrix (B × D) (E × F) ℂ :=
  ∑ i, (K i).kronecker (Y i)

def scalarCombine (K : I → Matrix B E ℂ) (x : I → ℂ) : Matrix B E ℂ :=
  ∑ i, x i • K i

theorem combine_eq (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    combine (columns V) (blocks y) = coeff ((V.applyPureVector y).reindex
      (Equiv.prodProdProdComm B E D F)).amp := by
  ext a b
  rw [combine, Matrix.sum_apply]
  rfl

theorem scalarCombine_eq (V : ReferenceIsometry I (B × E)) (x : PureVector I) :
    scalarCombine (columns V) x.amp = coeff (liftKet V x).amp := by
  ext a b
  rw [scalarCombine, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (x.amp i) (V.matrix (a, b) i)

theorem G_combine (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    G (combine (columns V) (blocks y)) = -jointEnt V y := by
  rw [combine_eq, G_unit, ent, PureVector.reindex_state]
  rfl

theorem G_scalarCombine (V : ReferenceIsometry I (B × E)) (x : PureVector I) :
    G (scalarCombine (columns V) x.amp) = -signal V.outputChannel x := by
  rw [scalarCombine_eq, G_unit, ent, liftKet_state, signal, output_eq_left]

end StrongAdditivity
