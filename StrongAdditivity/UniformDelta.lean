import StrongAdditivity.UniformRegulation

/-! # The supremum of the approximation errors over all sizes -/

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

/-- Errors of normalized square tuples over all finite dimensions. -/
def errors (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (a : ℝ) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Y : I → CMatrix A),
      tupleMass Y = 1 ∧ x = |objective o (flagged a K) C Y - J₀ K C Y|}

def delta (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (a : ℝ) :=
  sSup (errors o K C a)

theorem errors_upper (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : C.IsHermitian) :
    totalError I B a u.ε ∈ upperBounds (errors o K C a) := by
  rintro _ ⟨A,inferInstance,inferInstance,Y,hy,rfl⟩
  simpa only [hy,mul_one] using full_error o hk ha ha' hc Y

theorem error_le_delta (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : C.IsHermitian) {Y : I → CMatrix A}
    (hy : tupleMass Y = 1) :
    |objective o (flagged a K) C Y - J₀ K C Y| ≤ delta o K C a :=
  le_csSup (show BddAbove (errors o K C a) from ⟨_,errors_upper o hk ha ha' hc⟩)
    ⟨A,_,_,Y,hy,rfl⟩

theorem delta_bounds [Nonempty I] (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : C.IsHermitian) :
    0 ≤ delta o K C a ∧ delta o K C a ≤ totalError I B a u.ε := by
  let Y := blocks (basisKet (Classical.arbitrary I,(0:Fin 1),(0:Fin 1)))
  have hy : tupleMass Y = 1 := blocks_unit _
  exact ⟨(abs_nonneg _).trans (error_le_delta o hk ha ha' hc hy),
    csSup_le (s := errors o K C a) ⟨_,Fin 1,inferInstance,inferInstance,Y,hy,rfl⟩ (errors_upper o hk ha ha' hc)⟩

end StrongAdditivity.IntegralProbe
