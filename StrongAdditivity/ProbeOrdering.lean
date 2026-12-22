import StrongAdditivity.ProbeMeasure
import StrongAdditivity.JointMaps

/-! # Choosing one orientation of every row and column link -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

structure Ordering (u : Regulation I) where
  rows : Finset I
  cols : Finset I
  row : ∀ i, i ∈ rows ↔ u.row.mate i ∉ rows
  col : ∀ i, i ∈ cols ↔ u.col.mate i ∉ cols

omit [DecidableEq I] in
theorem orient (m : Matching I) :
    ∃ s : Finset I, ∀ i, i ∈ s ↔ m.mate i ∉ s := by
  let e := Fintype.equivFin I
  refine ⟨Finset.univ.filter (fun i => e i < e (m.mate i)),?_⟩
  intro i
  have he := e.injective.ne (m.ne i)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,m.flip,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h he.symm⟩

omit [DecidableEq I] in
theorem ordering_exists (u : Regulation I) : Nonempty (Ordering u) := by
  obtain ⟨r,hr⟩ := orient u.row
  obtain ⟨c,hc⟩ := orient u.col
  exact ⟨r,c,hr,hc⟩

variable {u : Regulation I} (o : Ordering u)

def horizontal (u : Regulation I) (i : I) := rowMap (u.row.ne i).symm
def vertical (u : Regulation I) (i : I) := colMap (u.col.ne i).symm

def probeSum : Average I := fun f =>
  (∑ i ∈ o.rows, probeAverage (horizontal u i) f) +
  (∑ i ∈ o.cols, probeAverage (vertical u i) f)

theorem exact_sum : Exact (probeSum o) := by
  unfold probeSum
  apply Exact.add
  · exact Exact.sum o.rows (fun i => probeAverage (horizontal u i))
      (fun i => exact_probe (joint_row _))
  · exact Exact.sum o.cols (fun i => probeAverage (vertical u i))
      (fun i => exact_probe (joint_col _))

omit [Fintype I] in
theorem sum_mass : mass (probeSum o) = (o.rows.card : ℝ) + o.cols.card := by
  change (∑ i ∈ o.rows, mass (probeAverage (horizontal u i))) +
    (∑ i ∈ o.cols, mass (probeAverage (vertical u i))) = _
  simp only [mass_probe,Finset.sum_const,nsmul_eq_mul,mul_one]

omit [Fintype I] [DecidableEq I] in
theorem Ordering.cover (i : I) : (i ∈ o.rows ∨ u.row.mate i ∈ o.rows) ∧
    (i ∈ o.cols ∨ u.col.mate i ∈ o.cols) := by
  exact ⟨or_iff_not_imp_left.mpr (fun h => Classical.byContradiction fun hh => h ((o.row i).mpr hh)),
    or_iff_not_imp_left.mpr (fun h => Classical.byContradiction fun hh => h ((o.col i).mpr hh))⟩

end StrongAdditivity.IntegralProbe
