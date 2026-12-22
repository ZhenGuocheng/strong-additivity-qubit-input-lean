import StrongAdditivity.ContinuousMaximum
import StrongAdditivity.RegulationSize

/-! # The finite-size maxima and the supremum over all block sizes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} {i : I} {W : CMatrix A}
variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a b δ : ℝ}

def scores (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Y : I → CMatrix A),
    tupleMass Y = 1 ∧ objective o K C Y = x}

def bestScore (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) : ℝ :=
  sSup (scores o K C)

def fixedScore (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (n : ℕ) : ℝ :=
  sSup (objective o K C '' {Z : I → CMatrix (Fin n) | tupleMass Z = 1})

omit [DecidableEq I] [DecidableEq E] in
theorem scores_nonempty [Nonempty I] (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) :
    (scores o K C).Nonempty := by
  classical
  let y : PureVector (I × (Unit × Unit)) := basisKet (Classical.arbitrary I,(),())
  exact ⟨_,Unit,inferInstance,inferInstance,blocks y,blocks_unit y,rfl⟩

theorem scores_bdd (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I) :
    BddAbove (scores o K C) := by
  obtain ⟨b,hb⟩ := upper_exists o hk C
  refine ⟨b,?_⟩
  rintro _ ⟨A,_,_,Z,hz,rfl⟩
  exact hb A Z hz

theorem best_unit (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I)
    (hy : tupleMass Y = 1) : objective o K C Y ≤ bestScore o K C :=
  le_csSup (scores_bdd o hk C) ⟨A,inferInstance,inferInstance,Y,hy,rfl⟩

theorem best_majorant (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian) :
    Majorant o K C (bestScore o K C) := by
  intro D _ _ Z
  exact homogeneous_bound Z hk hc (fun _ hz => best_unit o hk C hz)

omit [DecidableEq I] [DecidableEq E] in
theorem Attains.fixed {n : ℕ} {Z : I → CMatrix (Fin n)} (hz : Attains o K C Z) :
    fixedScore o K C n = objective o K C Z := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨Z,hz.unit,rfl⟩,?_⟩
  rintro _ ⟨X,hx,rfl⟩
  have he : tupleMass X = 1 := hx
  simpa only [he,mul_one] using hz.best X

variable [Nonempty I]

theorem near_best (o : Ordering u) (h : CycleData u K C a) (ho : SingleCycle u.row u.col)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (Z : I → CMatrix (Fin n)),
      Attains o K C Z ∧ (∀ i, IsUnit (Z i)) ∧
      bestScore o K C - η < fixedScore o K C n ∧ fixedScore o K C n ≤ bestScore o K C := by
  obtain ⟨x,⟨D,_,_,Y,hy,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (scores_nonempty o K C)
    (show bestScore o K C - η < bestScore o K C from sub_lt_self _ hη)
  obtain ⟨n,hn,Z,hz,he,hu⟩ := invertible_max o h ho hy
  refine ⟨n,hn,Z,hz,hu,?_⟩
  rw [hz.fixed]
  exact ⟨hx.trans_le he,best_unit o h.regular.orthogonal C hz.unit⟩

theorem approximate_max (o : Ordering u) (h : CycleData u K C a)
    (ho : SingleCycle u.row u.col) (M : ℝ) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (Z : I → CMatrix (Fin n)),
      Attains o K C Z ∧ (∀ i, IsUnit (Z i)) ∧
      0 ≤ bestScore o K C - objective o K C Z ∧
      bestScore o K C - objective o K C Z < Real.exp (-M) := by
  obtain ⟨n,hn,Z,hz,hu,hl,hr⟩ := near_best o h ho (Real.exp_pos (-M))
  rw [hz.fixed] at hl hr
  exact ⟨n,hn,Z,hz,hu,sub_nonneg.mpr hr,by linarith⟩

end StrongAdditivity.IntegralProbe
