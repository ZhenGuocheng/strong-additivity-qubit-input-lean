import StrongAdditivity.PenaltyDirect
import StrongAdditivity.ProbeObjective

/-! # Direct sums for the two unscaled probe integrals -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}

theorem direct_unscaled (S : GainMap I) (z : A → I → ℂ) :
    unscaled S (diagonalTuple z) = ∑ j, unscaled S (oneEntry (z j)) := by
  simp only [unscaled,oneEntry,combine_diagonal,← Matrix.blockDiagonal_smul,G_blockDiagonal,
    Pi.smul_apply,Fintype.sum_unique,diagonalTuple,G_diagonal,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]

theorem direct_iterated {S : Parameter → GainMap I}
    (hs : Joint S) (hq : Continuous fun z => (S z).q) (z : A → I → ℂ) :
    iterated (fun x => unscaled (S x) (diagonalTuple z)) =
      ∑ j, iterated (fun x => unscaled (S x) (oneEntry (z j))) := by
  have he (Y : I → CMatrix A) := (probe_gain hs hq Y).1
  have hv (i : A) := (probe_gain hs hq (oneEntry (z i))).1
  rw [← product_integral (he _)]
  have hl (i : A) := product_integral (f := fun x => unscaled (S x) (oneEntry (z i))) (hv i)
  simp_rw [← hl]
  simp only [weighted,direct_unscaled,Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => hv i

theorem direct_pair (o : Ordering u) (z : A → I → ℂ) :
    pairObjective o (diagonalTuple z) = ∑ j, pairObjective o (oneEntry (z j)) := by
  have hr (i : I) :
      iterated (rowGain (diagonalTuple z) i (u.row.mate i)) =
        ∑ j, iterated (rowGain (oneEntry (z j)) i (u.row.mate i)) := by
    have he {D : Type} [Fintype D] [DecidableEq D] (Y : I → CMatrix D) :
        rowGain Y i (u.row.mate i) = fun x => unscaled (horizontal u i x) Y :=
      funext fun x => row_gain Y x (u.row.ne i).symm
    simp only [he]
    exact direct_iterated (joint_row _) (row_charges _) z
  have hc (i : I) :
      iterated (colGain (diagonalTuple z) i (u.col.mate i)) =
        ∑ j, iterated (colGain (oneEntry (z j)) i (u.col.mate i)) := by
    have he {D : Type} [Fintype D] [DecidableEq D] (Y : I → CMatrix D) :
        colGain Y i (u.col.mate i) = fun x => unscaled (vertical u i x) Y :=
      funext fun x => col_gain Y x (u.col.ne i).symm
    simp only [he]
    exact direct_iterated (joint_col _) (col_charges _) z
  simp only [pairObjective,hr,hc,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := o.rows),Finset.sum_comm (s := o.cols)]

end StrongAdditivity.IntegralProbe
