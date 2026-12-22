import StrongAdditivity.LinkActions

/-! # A compatible probe preserving all prescribed left actions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open scoped Matrix.Norms.L2Operator

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {N W : w.Operators}

/-- Only the right representatives are changed. The left multiplier is the same at
every vertex, even before passing to equivalence classes of sequences. -/
theorem prescribed (ha : w.LinkActions N W) (o : I) :
    ∃ v : w.Probe, ∀ j i, v.N j i = N i j := by
  obtain ⟨R,hr,hr₁,_⟩ := ha.compatible.select_col o
  obtain ⟨b,hb,ho,hu,hv⟩ := family_bounds ha.family R
  have he := family_error (P := ha.family) (Q := R) (fun i => (hr i).symm)
  have hh (j) : Actions u (w j).Y (rowActions ha.family j) (colActions R j) (b j) := by
    refine ⟨ho j,fun i => congrFun (ha.row i) j,fun i => congrArg Matrix.conjTranspose
      (congrFun (hr₁ i) j),fun i => (hu j i).1,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · exact (norm_star ((R i).R j)).trans_le (hv j i).2
    · exact ((ha.family i).relative j (hu j i).1 (hu j i).2).left
    · rw [family_T]
      exact ((R i).relative j (hv j i).1 (hv j i).2).right
  exact ⟨⟨rowActions ha.family,colActions R,b,hb,hh,he⟩,fun _ _ => rfl⟩

end StrongAdditivity.IntegralProbe
