import StrongAdditivity.ShearBlocks
import StrongAdditivity.ProbeRelative
import StrongAdditivity.ModularTransport
import StrongAdditivity.LabelCalculus

/-! # First and second coefficients of the Gram paths and the fixed diagonal at zero -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

def testMap (m : LinkKind) (i k : I) (c r : ℝ) (Y : I → CMatrix A) :=
  match m with
  | .row => rowProbe Y i k (coordinates (c,r))
  | .col => colProbe Y i k (coordinates (c,r))

def gain (c : ℝ) (b : Bool) := amp (coordinates (c,0)) b

def baseFactor (Y : I → CMatrix A) (i k : I) (c : ℝ) :=
  diagonalBlocks Y i k (coordinates (c,0))

def baseGram (Y : I → CMatrix A) (i k : I) (c : ℝ) (b : Bool) :=
  gain c b ^ 2 • rowG Y (if b then k else i)

def linGram (m : LinkKind) (F : CMatrix (Bool × A)) :=
  match m with
  | .row => cross F (jump A * F)
  | .col => F * (jump A + (jump A)ᴴ) * Fᴴ

def quadGram (m : LinkKind) (F : CMatrix (Bool × A)) :=
  match m with
  | .row => (jump A * F) * (jump A * F)ᴴ
  | .col => 0

theorem gain_pos (c : ℝ) (b : Bool) : 0 < gain c b := by
  cases b
  · exact (scales c 0).1
  · exact (scales c 0).2.1

theorem gain_sq (c : ℝ) : gain c false ^ 2 + gain c true ^ 2 = 1 := unit_weights _

theorem gain_ratio (c : ℝ) : gain c false / gain c true = Real.exp (c/2) :=
  (scales c 0).2.2

theorem base_pos (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) :
    (baseGram Y i k c b).PosDef := (gram_positive (h _)).smul (pow_pos (gain_pos _ _) 2)

omit [Fintype A] [DecidableEq A] in
theorem base_eq (Y : I → CMatrix A) (i k : I) (c r : ℝ) :
    diagonalBlocks Y i k (coordinates (c,r)) = baseFactor Y i k c := rfl

omit [DecidableEq A] in
theorem base_square (Y : I → CMatrix A) (i k : I) (c : ℝ) :
    baseFactor Y i k c * (baseFactor Y i k c)ᴴ = labelOp (baseGram Y i k c) := by
  unfold baseFactor diagonalBlocks
  rw [labelOp_adj,labelOp_mul]
  congr 1
  funext b
  simp only [baseGram,gain,rowG,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,sq]

theorem test_unit (h : ∀ i, IsUnit (Y i)) (m : LinkKind) (i k : I) (c r : ℝ) :
    IsUnit (testMap m i k c r Y) := by
  cases m
  · exact row_unit Y h i k c r
  · exact col_unit Y h i k c r

theorem gram_path (Y : I → CMatrix A) (i k : I) (c : ℝ) (m : LinkKind)
    (hr : r ∈ Icc (0:ℝ) (1/2)) :
    let F := baseFactor Y i k c
    let Z := testMap m i k c r Y
    Z*Zᴴ = F*Fᴴ + r • linGram m F + r^2 • quadGram m F := by
  cases m
  · simp only [testMap,rowProbe,base_eq,shear_tensor,mix_coordinates c hr,
      Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul,star_trivial,Matrix.mul_add,Matrix.mul_smul,smul_smul,
      linGram,cross,quadGram,smul_add,sq]
    abel
  · simp only [testMap,colProbe,base_eq,Matrix.conjTranspose_mul,linGram,quadGram,
      smul_zero,add_zero]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (_ ⊗ₖ _)ᴴ,root_tensor,mix_coordinates c hr,
      Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

end StrongAdditivity.IntegralProbe
