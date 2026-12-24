import StrongAdditivity.ResetDilation
import StrongAdditivity.TwoRow

/-! # Equivalence of the two reset descriptions and additivity at order one -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Reset
open scoped MatrixOrder ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {b : PureVector B} {e : PureVector E}
    {V : Matrix (B × E) A ℂ} {L : Matrix B A ℂ} {U : Matrix E A ℂ}

open RankSpace

theorem equal_channel {Φ Ψ : Channel A B} (h : ∀ X, Φ.map X = Ψ.map X) : Φ = Ψ := by
  have he : Φ.map = Ψ.map := LinearMap.ext h
  cases Φ
  cases Ψ
  simp only [Channel.mk.injEq]
  exact he

/-- The two descriptions in Section S2 are equivalent for a fixed reset vector. -/
theorem characterization (Φ : Channel A B) (b : PureVector B) :
    (∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (e : PureVector E)
      (W : ReferenceIsometry A (B × E)), InCross W.matrix b e ∧ W.outputChannel = Φ) ↔
    ∃ L : Matrix B A ℂ, Lᴴ * L ≤ 1 ∧ ∀ X, Φ.map X = formula L b X := by
  constructor
  · rintro ⟨E,_,_,e,W,h,rfl⟩
    exact ⟨extract W.matrix e,h.channel⟩
  · rintro ⟨T,ht,he⟩
    obtain ⟨hs,hm⟩ := representation b ht
    exact ⟨Option A,inferInstance,inferInstance,basisKet none,dilation b ht,
      hs,equal_channel (fun X => (hm X).trans (he X).symm)⟩

theorem InCross.strong {W : ReferenceIsometry A (B × E)}
    (h : InCross W.matrix b e) : StrongChannel W.outputChannel := by
  apply strongChannel_of_lift W
  intro ρ D F _ _ _ _ ω hω
  apply mixed_cross (cross_of_rows two_row_compression)
  rw [hω,supp_lift]
  refine ⟨b.amp,e.amp,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨x,_,rfl⟩ := (mem_imageSpace W _ v).mp hv
  exact h x

theorem strong (Φ : Channel A B) (b : PureVector B) (hl : Lᴴ * L ≤ 1)
    (he : ∀ X, Φ.map X = formula L b X) : StrongChannel Φ := by
  obtain ⟨E,_,_,e,W,h,rfl⟩ := (characterization Φ b).mpr ⟨L,hl,he⟩
  exact h.strong

theorem minimum [Nonempty A] {C D : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] (Φ : Channel A B) (b : PureVector B) (hl : Lᴴ * L ≤ 1)
    (he : ∀ X, Φ.map X = formula L b X) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  (strong Φ b hl he).minimum Ψ

end Reset

end StrongAdditivity
