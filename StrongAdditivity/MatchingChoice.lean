import StrongAdditivity.Matching

/-! # Choosing one representative of each matched pair while fixing a given vertex -/

noncomputable section
namespace StrongAdditivity.Matching

variable {I : Type} (m : Matching I)

theorem representatives (o : I) :
    ∃ f : I → I, f o = o ∧ (∀ i, f (m.mate i) = f i) ∧
      ∀ i, f i = i ∨ f i = m.mate i := by
  classical
  let s : I → Set I := fun i => {i,m.mate i}
  have hn (i : I) : (s i).Nonempty := ⟨i,by simp [s]⟩
  let choice (a : Set I) (ha : a.Nonempty) : I := if o ∈ a then o else ha.choose
  let f : I → I := fun i => choice (s i) (hn i)
  refine ⟨f,by simp [f,choice,s],?_,?_⟩
  · intro i
    have he : s (m.mate i) = s i := by
      ext k
      simp only [s,m.flip,Set.mem_insert_iff,Set.mem_singleton_iff,or_comm]
    have hg : ∀ (a b : Set I) (ha : a.Nonempty) (hb : b.Nonempty), a = b →
        choice a ha = choice b hb := by
      rintro a _ ha hb rfl
      rfl
    exact hg _ _ (hn _) (hn _) he
  · intro i
    change f i ∈ s i
    unfold f choice
    split
    · assumption
    · exact (hn i).choose_spec

end StrongAdditivity.Matching
