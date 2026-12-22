import StrongAdditivity.MeanCalculus
import StrongAdditivity.ShearGram
import StrongAdditivity.ProbeObjective

/-! # Uniform control of the integrated row and column probe losses -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {u : Regulation I} (o : Ordering u)

def probeLoss (o : Ordering u) :=
  ((o.rows.card : ℝ) + o.cols.card) * (Real.log (1/4) - 2)

omit [DecidableEq A] in
theorem Flat.diagonal (h : Flat Y i W) (w : I → ℝ) :
    Mean Y i W (fun X => ∑ j, w j * hsSq (X j)) (w i) := by
  have he (s : ℝ) : ∑ j, w j * hsSq (shiftOne Y i W s j) =
      (∑ j, w j * hsSq (Y j)) + s^2*(w i * hsSq W) := by
    rw [change_sum i (fun j => w j * hsSq (Y j)) (fun j => w j * hsSq (shiftOne Y i W s j))
      (fun j hj => by rw [shift_away Y i W s hj]),shift_at]
    simp only [hsSq,h s,Matrix.trace_add,Complex.add_re,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
    ring
  intro t
  simp only [he,neg_sq]
  linarith

theorem Flat.probes (h : Flat Y i W) : Mean Y i W (value (probeSum o)) (probeLoss o) := by
  have hr (j : I) : Mean Y i W (value (probeAverage (horizontal u j))) (Real.log (1/4)-2) := by
    apply mean_probe (joint_row _)
    intro z
    have ht := h.gain (rowMap (u.row.ne j).symm z) (by norm_num : (0:ℝ) < 1/4) (by norm_num)
      (row_lower _ z Y i)
    rw [← show (Fintype.card Bool : ℝ) = 2 by norm_num]
    exact ht
  have hc (j : I) : Mean Y i W (value (probeAverage (vertical u j))) (Real.log (1/4)-2) := by
    apply mean_probe (joint_col _)
    intro z
    have ht := h.gain (colMap (u.col.ne j).symm z) (by norm_num : (0:ℝ) < 1/4) (by norm_num)
      (col_lower _ z Y i)
    rw [← show (Fintype.card Bool : ℝ) = 2 by norm_num]
    exact ht
  rw [probeLoss,add_mul]
  exact (Mean.sum (s := o.rows) (F := fun j => value (probeAverage (horizontal u j)))
    (fun j _ => hr j)).add (Mean.sum (s := o.cols)
      (F := fun j => value (probeAverage (vertical u j))) (fun j _ => hc j))

set_option maxHeartbeats 500000 in
theorem Flat.adj_probes (h : Flat Y i W) :
    Mean Y i W (fun Z => value (probeSum o) (adjBlocks Z)) (probeLoss o) := by
  have he (S : Parameter → GainMap I) :
      (fun Z : I → CMatrix A => value (probeAverage S) (adjBlocks Z)) =
      value (probeAverage (fun z => (S z).adj)) := by
    funext Z
    simp only [value,probeAverage,integrate,GainMap.value_adj]
  have hr (j : I) : Mean Y i W (fun Z => value (probeAverage (horizontal u j)) (adjBlocks Z))
      (Real.log (1/4)-2) := by
    rw [he]
    apply mean_probe (Joint.adj (joint_row _))
    intro z
    have ht := h.gain (rowMap (u.row.ne j).symm z).adj (by norm_num : (0:ℝ) < 1/4)
      (by norm_num) (adj_row_lower _ z Y i)
    rw [← show (Fintype.card Bool : ℝ) = 2 by norm_num]
    exact ht
  have hc (j : I) : Mean Y i W (fun Z => value (probeAverage (vertical u j)) (adjBlocks Z))
      (Real.log (1/4)-2) := by
    rw [he]
    apply mean_probe (Joint.adj (joint_col _))
    intro z
    have ht := h.gain (colMap (u.col.ne j).symm z).adj (by norm_num : (0:ℝ) < 1/4)
      (by norm_num) (adj_col_lower _ z Y i)
    rw [← show (Fintype.card Bool : ℝ) = 2 by norm_num]
    exact ht
  rw [probeLoss,add_mul]
  exact (Mean.sum (s := o.rows) (F := fun j Z => value (probeAverage (horizontal u j)) (adjBlocks Z))
    (fun j _ => hr j)).add (Mean.sum (s := o.cols)
      (F := fun j Z => value (probeAverage (vertical u j)) (adjBlocks Z)) (fun j _ => hc j))

theorem Flat.pair (h : Flat Y i W) :
    Mean Y i W (pairObjective o) (4*probeLoss o + fee o i) := by
  rw [show pairObjective o = (fun Z : I → CMatrix A => 4 * value (probeSum o) Z +
      ∑ j, fee o j * hsSq (Z j)) from funext (fee_identity o)]
  exact ((h.probes o).smul (by norm_num : (0:ℝ) ≤ 4)).add (h.diagonal (fee o))

theorem Flat.adj_pair (h : Flat Y i W) :
    Mean Y i W (fun Z => pairObjective o (adjBlocks Z)) (4*probeLoss o + fee o i) := by
  have he (Z : I → CMatrix A) (j : I) : hsSq (adjBlocks Z j) = hsSq (Z j) := by
    rw [adjBlocks,hsSq,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm,hsSq]
  simp_rw [fee_identity o,he]
  exact ((h.adj_probes o).smul (by norm_num : (0:ℝ) ≤ 4)).add (h.diagonal (fee o))

end StrongAdditivity.IntegralProbe
