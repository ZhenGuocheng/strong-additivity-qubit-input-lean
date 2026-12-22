import StrongAdditivity.TestTaylor
import StrongAdditivity.RemoveShear

/-! # Removing the label factors from the residual before extracting its two corners -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind}

theorem change_shear {G J M X F E : CMatrix A} (h : J*G = 1) (hm : M*G = G*M) :
    J * (commMat X M * (G*F) - G*E) = commMat (J*X*G) M * F - E := by
  have hj : J*M = M*J := by
    calc
      J*M = J*(M*G)*J := by rw [Matrix.mul_assoc,Matrix.mul_assoc,mul_eq_one_comm.mp h,
        Matrix.mul_one]
      _ = M*J := by rw [hm,← Matrix.mul_assoc,h,Matrix.one_mul]
  simp only [commMat,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,h,Matrix.one_mul]
  rw [Matrix.mul_assoc (J * X) M G,hm,← Matrix.mul_assoc,hj]

def reduced (m : LinkKind) (Y N : I → CMatrix A) (i k : I) (c r : ℝ) :=
  commMat (testLog m Y i k c r) (labelOp (liftPair N i k)) * baseFactor Y i k c -
    baseFactor (omegaBlocks Y (act N Y)) i k c

def rawSquare (m : LinkKind) (Y N : I → CMatrix A) (i k : I) (z : Parameter) :=
  match m with
  | .row => rowSquare Y N i k z
  | .col => colSquare Y N i k z

theorem reduce_row (hn : N k = N i) (Y : I → CMatrix A) (c : ℝ)
    (hr : r ∈ Icc (0:ℝ) (1/2)) :
    (1 - r • jump A) * defect (testMap .row i k c r) Y N i k = reduced .row Y N i k c r := by
  let z := coordinates (c,r)
  have h : (1 - r • jump A) * (shear z ⊗ₖ (1 : CMatrix A)) = 1 := by
    simpa only [z,mix_coordinates c hr] using shear_cancel (A := A) z
  have hm : labelOp (liftPair N i k) * (shear z ⊗ₖ (1 : CMatrix A)) =
      (shear z ⊗ₖ (1 : CMatrix A)) * labelOp (liftPair N i k) := by
    have he : liftPair N i k = fun _ => N i := by funext b; cases b <;> simp [liftPair,hn]
    rw [he,shear_comm]
  have he : shear z ⊗ₖ (1 : CMatrix A) = 1 + r • jump A := by
    rw [shear_tensor,mix_coordinates c hr]
  unfold defect
  change _ * (commMat _ _ * ((shear z ⊗ₖ (1 : CMatrix A)) * baseFactor Y i k c) -
    (shear z ⊗ₖ (1 : CMatrix A)) * baseFactor (omegaBlocks Y (act N Y)) i k c) = _
  rw [change_shear h hm,he]
  rfl

theorem reduce_col (Y N : I → CMatrix A) (i k : I) (c r : ℝ) :
    defect (testMap .col i k c r) Y N i k =
      reduced .col Y N i k c r * (root (coordinates (c,r)) ⊗ₖ (1 : CMatrix A)) := by
  rw [reduced,Matrix.sub_mul,Matrix.mul_assoc]
  rfl

theorem reduced_hs (hn : m = .row → N k = N i) (Y : I → CMatrix A) (c : ℝ)
    (hr : r ∈ Icc (0:ℝ) (1/2)) :
    HS (reduced m Y N i k c r) ≤ 2 * √(rawSquare m Y N i k (coordinates (c,r))) := by
  cases m
  · rw [← reduce_row (hn rfl) Y c hr]
    exact (left_shear_hs _ hr).trans_eq (congrArg (fun x : ℝ => 2 * x) (HS_sqrt _))
  · apply (right_root_hs (coordinates (c,r)) _).trans
    rw [← reduce_col,HS_sqrt]
    exact le_rfl

end StrongAdditivity.IntegralProbe
