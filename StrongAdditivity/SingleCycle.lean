import StrongAdditivity.OrbitCompatibility

/-! # The sole closing equation, with an arbitrary root -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o a b d e f : I}

theorem single_pair (w : u.Samples K C) (p : PairOrbit u.row u.col o a) : w.Single o := by
  let X := w.rowBridge o a p.r₀
  let Y := w.colBridge a o p.c₁
  let G := Y.comp X
  refine ⟨G.toWire,fun T hc => (G.loop _).mp ?_,fun N hn => ?_⟩
  · exact Bridge.push_chain (hc.row_push p.r₀) (hc.col_push p.c₁)
  · obtain ⟨T,h₀,h₁⟩ := p.glue (V := w.EndAt) N (X.push N)
    refine ⟨T,compatible2 p ?_ ?_,h₀⟩
    · rw [h₀,h₁]
    · rw [h₀,h₁]
      have he := (G.loop _).mpr hn
      rw [show G = Y.comp X from rfl,Bridge.comp_push] at he
      exact he

theorem single_hex (w : u.Samples K C) (p : HexOrbit u.row u.col o a b d e f) :
    w.Single o := by
  let X₀ := w.rowBridge o a p.r₀
  let X₁ := w.colBridge a b p.c₁
  let X₂ := w.rowBridge b d p.r₂
  let X₃ := w.colBridge d e p.c₃
  let X₄ := w.rowBridge e f p.r₄
  let X₅ := w.colBridge f o p.c₅
  let G := X₅.comp (X₄.comp (X₃.comp (X₂.comp (X₁.comp X₀))))
  refine ⟨G.toWire,fun T hc => (G.loop _).mp ?_,fun N hn => ?_⟩
  · have h₁ := Bridge.push_chain (hc.row_push p.r₀) (hc.col_push p.c₁)
    have h₂ := Bridge.push_chain h₁ (hc.row_push p.r₂)
    have h₃ := Bridge.push_chain h₂ (hc.col_push p.c₃)
    have h₄ := Bridge.push_chain h₃ (hc.row_push p.r₄)
    exact Bridge.push_chain h₄ (hc.col_push p.c₅)
  · let A := X₀.push N
    let B₁ := X₁.push A
    let D := X₂.push B₁
    let E₁ := X₃.push D
    let F := X₄.push E₁
    obtain ⟨T,h₀,h₁,h₂,h₃,h₄,h₅⟩ := p.glue (V := w.EndAt) N A B₁ D E₁ F
    refine ⟨T,compatible6 p ?_ ?_ ?_ ?_ ?_ ?_,h₀⟩
    · rw [h₀,h₁]
    · rw [h₁,h₂]
    · rw [h₂,h₃]
    · rw [h₃,h₄]
    · rw [h₄,h₅]
    · rw [h₅,h₀]
      have he := (G.loop _).mpr hn
      simp only [G,Bridge.comp_push] at he
      exact he

theorem single (w : u.Samples K C) (h : SingleCycle u.row u.col) (i : I) : w.Single i := by
  rcases h i with ⟨_,hp⟩|⟨_,_,_,_,_,hp⟩
  · exact single_pair w hp
  · exact single_hex w hp

end StrongAdditivity.Regulation.Samples
