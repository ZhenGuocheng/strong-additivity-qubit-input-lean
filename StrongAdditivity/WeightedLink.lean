import StrongAdditivity.LinkCommutator
import StrongAdditivity.DualJump

/-! # Weighted horizontal pairs recover logarithmic commutators at both endpoints -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {i k : I} {t : ℝ} {N : I → CMatrix A}

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem respects (hn : N k = N i) (t : ℝ) :
    Respects (rowLink i k t) N (fun _ => N i) := by
  intro l _ b he
  cases b
  · by_cases hl : l = i
    · rw [hl]
    · simp [rowLink,hl] at he
  · by_cases hl : l = k
    · rw [hl,hn]
    · simp [rowLink,hl] at he

def multiplier (b : Bool) (t : ℝ) := if b then √t else 1

omit [Fintype A] [DecidableEq A] in
theorem extract (b : Bool) (i k : I) (t : ℝ) (Y : I → CMatrix A) :
    linkBlock b (combine (rowLink i k t) Y) = multiplier b t • Y (if b then k else i) := by
  ext x y
  change combine (rowLink i k t) Y ((),x) (b,y) = _
  cases b <;> simp [multiplier,rowLink_left,rowLink_right,Complex.real_smul]

def mixed (Y : I → CMatrix A) (i k : I) (t : ℝ) :=
  cfc Real.log (rowG Y i + t • rowG Y k)

theorem extract_log (h : i ≠ k) (ht : 0 ≤ t) (ht' : t ≤ 1) (Y Z : I → CMatrix A) (b : Bool) :
    linkBlock b ((GainMap.pair h ht ht').leftLog Y Z) =
      multiplier b t • ((mixed Y i k t - logLeft (Y (if b then k else i))) *
        Z (if b then k else i)) := by
  have he : (rowG Y i + t • rowG Y k).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp
      (add_nonneg (rowG_pos Y i) (smul_nonneg ht (rowG_pos Y k)))).isHermitian
  have hl : logLeft (combine (rowLink i k t) Y) = (1 : CMatrix Unit) ⊗ₖ mixed Y i k t := by
    rw [logLeft,rowLink_gram i k ht]
    exact cfc_tensor_one_left Unit he Real.log
  change linkBlock b (logLeft (combine (rowLink i k t) Y) * combine (rowLink i k t) Z -
    combine (rowLink i k t) (fun j => logLeft (Y j) * Z j)) = _
  rw [linkBlock_sub,hl,linkBlock_mul,extract,extract,Matrix.sub_mul,Matrix.mul_smul,smul_sub]

theorem extract_residual (h : i ≠ k) (hn : N k = N i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (Y : I → CMatrix A) (b : Bool) :
    linkBlock b ((GainMap.pair h ht ht').residual Y (act N Y)) =
      multiplier b t • (commMat (mixed Y i k t - logLeft (Y (if b then k else i))) (N i) *
        Y (if b then k else i)) := by
  let S := GainMap.pair h ht ht'
  have hx : S.rightLog Y (act N Y) =
      labelOp (fun _ : Unit => N i) * (show LinkMatrix A from S.leftLog Y Y) :=
    GainMap.rightLog_act (S := S) Y (M := fun _ => N i) (respects hn t)
  have he : N (if b then k else i) = N i := by split <;> simp [hn]
  rw [GainMap.residual_eq]
  change linkBlock b (S.leftLog Y (act N Y)) - linkBlock b (S.rightLog Y (act N Y)) = _
  have hh : linkBlock b (S.rightLog Y (act N Y)) = N i * linkBlock b (S.leftLog Y Y) := by
    rw [hx]
    exact linkBlock_label b (N i) (S.leftLog Y Y)
  rw [hh]
  unfold S
  rw [extract_log,extract_log,act,he,Matrix.mul_smul]
  simp only [commMat,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,smul_sub]

theorem dual (S : GainMap I) (Y T : I → CMatrix A) :
    HS (S.residual (adjBlocks Y) (adjBlocks T)) = HS (S.adj.residual Y T) := by
  rw [GainMap.residual_eq,GainMap.residual_eq]
  exact S.dual_jump Y T T

end StrongAdditivity.IntegralProbe
