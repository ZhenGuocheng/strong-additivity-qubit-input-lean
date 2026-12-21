import StrongAdditivity.CycleMatchings

/-! # Alternating enumerations of the pair and the six-cycle -/

namespace StrongAdditivity

variable {I : Type} (r c : Matching I)

structure PairOrbit (o a : I) : Prop where
  r₀ : r.mate o = a
  c₁ : c.mate a = o
  covers : ∀ i, i = o ∨ i = a

structure HexOrbit (o a b d e f : I) : Prop where
  r₀ : r.mate o = a
  c₁ : c.mate a = b
  r₂ : r.mate b = d
  c₃ : c.mate d = e
  r₄ : r.mate e = f
  c₅ : c.mate f = o
  covers : ∀ i, i = o ∨ i = a ∨ i = b ∨ i = d ∨ i = e ∨ i = f
  nodup : [o,a,b,d,e,f].Nodup

def SingleCycle : Prop :=
  ∀ o : I, (∃ a, PairOrbit r c o a) ∨ ∃ a b d e f, HexOrbit r c o a b d e f

theorem pair_cycle : SingleCycle twoMatch twoMatch := by
  intro o
  left
  refine ⟨twoMatch.mate o,rfl,twoMatch.flip o,?_⟩
  fin_cases o <;> decide

theorem hex_cycle : SingleCycle sixRow sixCol := by
  intro o
  right
  let a := sixRow.mate o
  let b := sixCol.mate a
  let d := sixRow.mate b
  let e := sixCol.mate d
  let f := sixRow.mate e
  refine ⟨a,b,d,e,f,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  all_goals
    unfold f e d b a
    revert o
    decide

variable {r c} {o a b d e f : I} {V : I → Type}

theorem PairOrbit.glue (p : PairOrbit r c o a) (O : V o) (A : V a) :
    ∃ F : ∀ i, V i, F o = O ∧ F a = A := by
  classical
  have h : ∀ i, Nonempty (V i) := by
    intro i
    rcases p.covers i with rfl|rfl
    · exact ⟨O⟩
    · exact ⟨A⟩
  have ha : a ≠ o := p.r₀ ▸ r.ne o
  exact ⟨Function.update (Function.update (fun i => (h i).some) a A) o O,
    by simp,by simp [ha]⟩

theorem HexOrbit.glue (p : HexOrbit r c o a b d e f)
    (O : V o) (A : V a) (B : V b) (D : V d) (E : V e) (F : V f) :
    ∃ G : ∀ i, V i, G o = O ∧ G a = A ∧ G b = B ∧ G d = D ∧ G e = E ∧ G f = F := by
  classical
  have h : ∀ i, Nonempty (V i) := by
    intro i
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨O⟩
    · exact ⟨A⟩
    · exact ⟨B⟩
    · exact ⟨D⟩
    · exact ⟨E⟩
    · exact ⟨F⟩
  have hn := p.nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  refine ⟨Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun i => (h i).some) o O) a A) b B) d D) e E) f F,?_⟩
  rcases hn with ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,⟨h₆,h₇,h₈,h₉⟩,⟨h₁₀,h₁₁,h₁₂⟩,⟨h₁₃,h₁₄⟩,h₁₅,_⟩
  simp [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅]

end StrongAdditivity
