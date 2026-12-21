import StrongAdditivity.RowRestriction
import StrongAdditivity.ActVelocity
import StrongAdditivity.RepairLift

/-! # Logarithmic differences in the two blocks of a horizontal pair -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {i k : I} (h : i ≠ k)

abbrev plainPair (h : i ≠ k) := GainMap.pair h (zero_le_one : (0:ℝ) ≤ 1) le_rfl

def linkLog (Y : I → CMatrix A) (i k : I) := cfc Real.log (rowG Y i + rowG Y k)

theorem linkBlock_leftLog (Y Z : I → CMatrix A) (b : Bool) :
    linkBlock b ((plainPair h).leftLog Y Z) =
      (linkLog Y i k - logLeft (Y (if b then k else i))) * Z (if b then k else i) := by
  have he : (rowG Y i + rowG Y k).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (add_nonneg (rowG_pos Y i) (rowG_pos Y k))).isHermitian
  have hl : logLeft (combine (rowLink i k 1) Y) = (1 : CMatrix Unit) ⊗ₖ linkLog Y i k := by
    rw [logLeft,rowLink_gram i k zero_le_one, one_smul]
    exact cfc_tensor_one_left Unit he Real.log
  change linkBlock b (logLeft (combine (rowLink i k 1) Y) * combine (rowLink i k 1) Z -
    combine (rowLink i k 1) (fun j => logLeft (Y j) * Z j)) = _
  rw [linkBlock_sub,hl,linkBlock_mul,linkBlock_combine,linkBlock_combine,Matrix.sub_mul]

theorem linkBlock_rightLog (Y : I → CMatrix A) {N : I → CMatrix A} (hn : N k = N i)
    (b : Bool) :
    linkBlock b ((plainPair h).rightLog Y (act N Y)) =
      N i * ((linkLog Y i k - logLeft (Y (if b then k else i))) * Y (if b then k else i)) := by
  rw [GainMap.rightLog_act (S := plainPair h) Y
    (M := fun _ => N i) (rowLink_respects hn)]
  change linkBlock b (labelOp (fun _ : Unit => N i) * (show LinkMatrix A from (plainPair h).leftLog Y Y)) = _
  rw [linkBlock_label,linkBlock_leftLog]

end StrongAdditivity
