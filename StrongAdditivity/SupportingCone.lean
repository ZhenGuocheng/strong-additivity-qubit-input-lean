import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith

/-! # Supporting planes obtained by the Riesz extension theorem -/

noncomputable section
namespace StrongAdditivity

open Set LinearMap Submodule

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A supporting plane to a homogeneous convex function at a point interior
to its domain. The line through d and the vertical axis fix the slope and
normalization of the extension. -/
theorem support_cone (s : PointedCone ℝ (E × ℝ)) (d : E) (c : ℝ)
    (l : E →ₗ[ℝ] ℝ) (hl : l d = 1)
    (hline : ∀ t r : ℝ, (t • d, r) ∈ s → t * c ≤ r)
    (hint : ∀ y : E, ∃ t r : ℝ, (t • d + y,r) ∈ s) :
    ∃ L : E →ₗ[ℝ] ℝ, L d = c ∧ ∀ y r, (y,r) ∈ s → L y ≤ r := by
  let p := (ℝ ∙ d).prod (⊤ : Submodule ℝ ℝ)
  let h : (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ - c • l.comp (LinearMap.fst ℝ E ℝ)
  let f : (E × ℝ) →ₗ.[ℝ] ℝ := ⟨p,h.domRestrict p⟩
  have hmem (t r : ℝ) : (t • d,r) ∈ f.domain :=
    ⟨mem_span_singleton.mpr ⟨t,rfl⟩,mem_top⟩
  have he (z : f.domain) : f z = z.val.2 - c * l z.val.1 := rfl
  have hn : ∀ z : f.domain, (z : E × ℝ) ∈ s → 0 ≤ f z := by
    rintro ⟨⟨y,r⟩,hy⟩ hz
    rw [he]
    change 0 ≤ r - c * l y
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp (show y ∈ ℝ ∙ d from hy.1)
    rw [map_smul,smul_eq_mul,hl,mul_one,mul_comm]
    exact sub_nonneg.mpr (hline t r hz)
  have hu : ∀ y, ∃ z : f.domain, (z : E × ℝ) + y ∈ s := by
    rintro ⟨y,r⟩
    obtain ⟨t,v,hv⟩ := hint y
    refine ⟨⟨_,hmem t (v-r)⟩,?_⟩
    change (t • d + y,v-r+r) ∈ s
    rwa [sub_add_cancel]
  obtain ⟨g,hg,hpos⟩ := riesz_extension s f hn hu
  have hh (t r : ℝ) : g (t • d,r) = r - c * t := by
    rw [hg ⟨_,hmem t r⟩,he]
    simp only [map_smul,hl,smul_eq_mul,mul_one]
  let L := -(g.comp (LinearMap.inl ℝ E ℝ))
  refine ⟨L,?_,?_⟩
  · change -g (d,0) = c
    simpa using congrArg Neg.neg (hh 1 0)
  · intro y r hyr
    have hgr : g (0,r) = r := by simpa using hh 0 r
    have hz := hpos _ hyr
    rw [show (y,r) = (y,0) + ((0,r) : E × ℝ) by simp,map_add,hgr] at hz
    change -g (y,0) ≤ r
    linarith only [hz]

end StrongAdditivity
