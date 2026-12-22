import StrongAdditivity.ProbeOrdering
import StrongAdditivity.ProbeIntegral
import StrongAdditivity.ProbeProducts

/-! # The double-integral objective with the original unscaled weights -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {u : Regulation I} (o : Ordering u) (Y : I → CMatrix A)
    {i k : I} (z : Parameter)

/-- The row gain is evaluated on the triangularly mixed pair. -/
def rowGain (Y : I → CMatrix A) (i k : I) (z : Parameter) :=
  G (rowProbe Y i k z) - (first z ^ 2 * G (Y i) + (1+mix z^2) * second z^2 * G (Y k))

/-- The column gain uses the positive square root of the correlation matrix. -/
def colGain (Y : I → CMatrix A) (i k : I) (z : Parameter) :=
  G (colProbe Y i k z) - (first z ^ 2 * G (Y i) + second z^2 * G (Y k))

theorem row_gain (h : i ≠ k) : rowGain Y i k z = unscaled (rowMap h z) Y := by
  simp only [unscaled,row_form,row_weights,sum_charges,rowGain]
  rfl

theorem col_gain (h : i ≠ k) : colGain Y i k z = unscaled (colMap h z) Y := by
  simp only [unscaled,col_form,col_weights,sum_charges,colGain]
  rfl

def pairObjective :=
  (∑ i ∈ o.rows, iterated (rowGain Y i (u.row.mate i))) +
  (∑ i ∈ o.cols, iterated (colGain Y i (u.col.mate i)))

def fee (l : I) :=
  phi 4 * ((∑ i ∈ o.rows, meanCharge (horizontal u i) l) +
    (∑ i ∈ o.cols, meanCharge (vertical u i) l))

theorem fee_identity :
    pairObjective o Y = 4 * value (probeSum o) Y + ∑ l, fee o l * hsSq (Y l) := by
  have hr (i : I) : iterated (rowGain Y i (u.row.mate i)) =
      4 * value (probeAverage (horizontal u i)) Y +
      phi 4 * ∑ l, meanCharge (horizontal u i) l * hsSq (Y l) := by
    rw [show rowGain Y i (u.row.mate i) =
      (fun z => unscaled (horizontal u i z) Y) from funext fun z => row_gain Y z (u.row.ne i).symm]
    exact (probe_gain (joint_row _) (row_charges _) Y).2
  have hc (i : I) : iterated (colGain Y i (u.col.mate i)) =
      4 * value (probeAverage (vertical u i)) Y +
      phi 4 * ∑ l, meanCharge (vertical u i) l * hsSq (Y l) := by
    rw [show colGain Y i (u.col.mate i) =
      (fun z => unscaled (vertical u i z) Y) from funext fun z => col_gain Y z (u.col.ne i).symm]
    exact (probe_gain (joint_col _) (col_charges _) Y).2
  have he : value (probeSum o) Y =
      (∑ i ∈ o.rows, value (probeAverage (horizontal u i)) Y) +
      (∑ i ∈ o.cols, value (probeAverage (vertical u i)) Y) := rfl
  simp only [pairObjective,hr,hc,he,fee,Finset.sum_add_distrib,← Finset.mul_sum,
    mul_assoc,add_mul,Finset.sum_mul]
  rw [Finset.sum_comm (s := o.rows),Finset.sum_comm (s := o.cols)]
  ring

end StrongAdditivity.IntegralProbe
