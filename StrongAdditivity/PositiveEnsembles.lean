import StrongAdditivity.Isometry

/-! # Isometric transport of finite ensembles on their positive-weight labels -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]

theorem sum_active (w : Law I) {G : Type} [AddCommMonoid G] (f : I → G)
    (h : ∀ i, w i = 0 → f i = 0) :
    (∑ i : {i // 0 < w i}, f i.val) = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ 0 < w i}))
    (f := fun i => f i.val) (fun i _ => h i.val (le_antisymm (not_lt.mp i.property)
      (w.nonneg _))),add_zero] at he
  exact he

def positiveLaw (w : Law I) : Law {i // 0 < w i} :=
  ⟨fun i => w i.val,fun i => i.property.le,(sum_active w w (fun _ h => h)).trans w.sum⟩

theorem positive_mean (w : Law I) (f : I → ℝ) :
    (∑ i : {i // 0 < w i}, positiveLaw w i * f i.val) = ∑ i, w i * f i :=
  sum_active w (fun i => w i * f i) (fun _ h => by rw [h,zero_mul])

theorem positive_mix (w : Law I) (x : I → State A) :
    (positiveLaw w).mix (fun i => x i.val) = w.mix x := by
  apply State.ext
  rw [Law.mix_matrix,Law.mix_matrix]
  exact sum_active w (fun i => w i • (x i).matrix) (fun _ h => by rw [h,zero_smul])

theorem lift_ket_injective (V : ReferenceIsometry A B) : Function.Injective (liftKet V) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  simp only [liftKet,PureVector.mk.injEq] at h ⊢
  simpa only [Matrix.mulVec_mulVec,V.isometry,Matrix.one_mulVec] using
    congrArg (fun z => V.matrixᴴ *ᵥ z) h

/-- A zero-weight signal need not belong to the range of V. All positive-weight
signals have a unique preimage and every weighted objective is preserved. -/
theorem ensemble_bijection (V : ReferenceIsometry A B) (ρ : State A) (w : Law I)
    (y : I → PureVector B) (he : w.mix (fun i => (y i).state) = liftState V ρ) :
    ∃! x : {i // 0 < w i} → PureVector A,
      (positiveLaw w).mix (fun i => (x i).state) = ρ ∧
      (∀ i, (x i).amp ∈ supp ρ) ∧ (∀ i, liftKet V (x i) = y i.val) ∧
      ∀ f : PureVector B → ℝ, (∑ i, positiveLaw w i * f (liftKet V (x i))) =
        ∑ i, w i * f (y i) := by
  obtain ⟨x,hx,hs,hy⟩ := pullback_ensemble V ρ (positiveLaw w) (fun i => y i.val)
    (fun i => i.property) ((positive_mix w (fun i => (y i).state)).trans he)
  refine ⟨x,⟨hx,hs,hy,?_⟩,?_⟩
  · intro f
    simp_rw [hy]
    exact positive_mean w (fun i => f (y i))
  intro z hz
  funext i
  exact lift_ket_injective V ((hz.2.2.1 i).trans (hy i).symm)

end StrongAdditivity.Paper
