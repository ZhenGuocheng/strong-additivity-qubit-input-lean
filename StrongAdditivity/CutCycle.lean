import StrongAdditivity.TreeFrame

/-! # The common coordinates on the two cut cycles -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable {r : I}

theorem tree_pair (w : u.Samples K C) (p : PairOrbit u.row u.col v d) :
    Nonempty (w.TreeFrame v) := by
  have h := FrequencyPath.nil (w := w) v
  refine ⟨⟨fun _ => 1,rfl,?_,fun _ => rfl,?_⟩⟩
  · intro i
    rcases p.covers i with rfl|rfl
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h.row_extension p.r₀⟩
  · intro i hi hk
    rcases p.covers i with rfl|rfl
    · exact (hi rfl).elim
    · exact (hk p.c₁).elim

theorem tree_hex (w : u.Samples K C) (p : HexOrbit u.row u.col v d e f g r) :
    Nonempty (w.TreeFrame v) := by
  let X := w.connector .col e d * 1
  let Y := w.connector .col g f * X
  obtain ⟨L,h₀,h₁,h₂,h₃,h₄,h₅⟩ := p.glue (V := fun _ => SeqMat w.Sizes) 1 1 X X Y Y
  have hd := (FrequencyPath.nil (w := w) v).row_extension p.r₀
  have he := hd.col_extension p.c₁
  have hf := he.row_extension p.r₂
  have hg := hf.col_extension p.c₃
  have hr := hg.row_extension p.r₄
  refine ⟨⟨L,h₀,?_,?_,?_⟩⟩
  · intro i
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h₀]; exact ⟨0,by decide,.nil _⟩
    · rw [h₁]; exact ⟨1,by decide,hd⟩
    · rw [h₂]; exact ⟨2,by decide,he⟩
    · rw [h₃]; exact ⟨3,by decide,hf⟩
    · rw [h₄]; exact ⟨4,by decide,hg⟩
    · rw [h₅]; exact ⟨5,by decide,hr⟩
  · intro i
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [p.r₀,h₀,h₁]
    · rw [u.row.mate_eq.mpr p.r₀.symm,h₀,h₁]
    · rw [p.r₂,h₂,h₃]
    · rw [u.row.mate_eq.mpr p.r₂.symm,h₂,h₃]
    · rw [p.r₄,h₄,h₅]
    · rw [u.row.mate_eq.mpr p.r₄.symm,h₄,h₅]
  · intro i hi hk
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    · rw [p.c₁,h₁,h₂]; exact rightFrom_step _ _ _ _
    · rw [u.col.mate_eq.mpr p.c₁.symm,h₁,h₂]; exact (rightFrom_step _ _ _ _).symm
    · rw [p.c₃,h₃,h₄]; exact rightFrom_step _ _ _ _
    · rw [u.col.mate_eq.mpr p.c₃.symm,h₃,h₄]; exact (rightFrom_step _ _ _ _).symm
    · exact (hk p.c₅).elim

theorem cut_tree (w : u.Samples K C) (hc : SingleCycle u.row u.col) (v : I) :
    Nonempty (w.TreeFrame v) := by
  rcases hc v with ⟨_,p⟩|⟨_,_,_,_,_,p⟩
  · exact tree_pair w p
  · exact tree_hex w p

end StrongAdditivity.Regulation.Samples
