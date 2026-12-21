import StrongAdditivity.WireAction
import StrongAdditivity.CoherentChoice

/-! # Realizing a compatible family by a probe with prescribed values at the root -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {P Q : w.Family}
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def rowActions (P : w.Family) : w.Tuples := fun j i => (P i).L j
def colActions (P : w.Family) : w.Tuples := fun j i => ((P i).R j)ᴴ

theorem family_T (P : w.Family) (j : ℕ) (i : I) :
    revAct (colActions P j) (w j).Y i = (P i).L j * (w j).Y i := by
  rw [revAct,colActions,conjTranspose_conjTranspose]
  exact (congrFun (P i).map j).symm

theorem family_error (h : ∀ i, (P i).Same (Q i)) :
    w.scale.Fast fun j => √(tupleMass
      (act (rowActions P j) (w j).Y - revAct (colActions Q j) (w j).Y)) := by
  simp only [tupleMass_eq,Pi.sub_apply,family_T,act,rowActions]
  apply DecayScale.Fast.sqrt
  apply DecayScale.Fast.sum (f := fun i j =>
    HS ((P i).L j * (w j).Y i - (Q i).L j * (w j).Y i)^2)
  intro i
  simp only [sq]
  exact DecayScale.Fast.mul (h i) (h i)

theorem Compatible.probe (hp : w.Compatible P) (o : I) :
    ∃ v : w.Probe, (∀ j, v.N j o = (P o).L j) ∧ (∀ j, v.W j o = ((P o).R j)ᴴ) ∧
      (∀ i, w.scale.Near (fun j => v.D j i) ((P i).L * w.block i)) ∧
      (∀ i, w.scale.Near (fun j => v.T j i) ((P i).L * w.block i)) := by
  obtain ⟨L,hl,hl₁,hl₂⟩ := hp.select_row o
  obtain ⟨R,hr,hr₁,hr₂⟩ := hp.select_col o
  obtain ⟨b,hb,ho,hu,hv⟩ := family_bounds L R
  have he := family_error (P := L) (Q := R) (fun i => (hl i).trans (hr i).symm)
  have ha (j) : Actions u (w j).Y (rowActions L j) (colActions R j) (b j) := by
    refine ⟨ho j,fun i => congrFun (hl₁ i) j,fun i => congrArg Matrix.conjTranspose
      (congrFun (hr₁ i) j),fun i => (hu j i).1,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · exact (norm_star ((R i).R j)).trans_le (hv j i).2
    · exact ((L i).relative j (hu j i).1 (hu j i).2).left
    · rw [family_T]
      exact ((R i).relative j (hv j i).1 (hv j i).2).right
  refine ⟨⟨rowActions L,colActions R,b,hb,ha,he⟩,fun j => congrFun hl₂ j,
    fun j => congrArg Matrix.conjTranspose (congrFun hr₂ j),fun i => hl i,fun i => ?_⟩
  change w.scale.Near (fun j => revAct (colActions R j) (w j).Y i) _
  simp only [family_T]
  exact hr i

end StrongAdditivity.Regulation.Samples
