import StrongAdditivity.ShiftedState
import StrongAdditivity.GramCurve

/-! # The linear array of six amplitudes -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Matrix.Norms.L2Operator

def sixArray (v : Slot → ℂ) := coeff (sixIso.matrix *ᵥ v)

theorem six_on (v : Slot → ℂ) (s : Slot) :
    sixArray v (position s).1 (position s).2 = v s := by
  simp only [sixArray, coeff, Matrix.of_apply, Prod.mk.eta, Matrix.mulVec, dotProduct,
    six_entry, position_injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem six_off (v : Slot → ℂ) (i : Tri) : sixArray v i i = 0 := by
  have hn (s : Slot) : (i,i) ≠ position s := by
    intro he
    exact (position_edge s).1 (by rw [← he])
  simp [sixArray, coeff, Matrix.mulVec, dotProduct, six_entry, hn]

theorem six_induction {P : Tri → Tri → Prop}
    (h0 : ∀ i, P i i) (hs : ∀ s, P (position s).1 (position s).2) :
    ∀ i j, P i j := by
  intro i j
  by_cases h : i = j
  · subst j
    exact h0 i
  obtain ⟨s, he⟩ := position_covers i j h
  simpa only [he] using hs s

theorem sixArray_smul (c : ℂ) (v : Slot → ℂ) : sixArray (c • v) = c • sixArray v := by
  apply Matrix.ext
  apply six_induction <;> intro <;>
    simp only [Matrix.smul_apply, six_off, smul_zero, six_on, Pi.smul_apply]

theorem sixArray_energy (v : Slot → ℂ) :
    hsSq (sixArray v) = ∑ i, Complex.normSq (v i) := by
  let f := fun a : Tri × Tri => Complex.normSq (sixArray v a.1 a.2)
  rw [hsSq_sum]
  change (∑ i, ∑ j, f (i,j)) = _
  rw [← Fintype.sum_prod_type]
  have he : ∑ a ∈ Finset.univ.image position, f a = ∑ a, f a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨i,j⟩ _ h
    have he : i = j := by
      by_contra hh
      obtain ⟨s, hs⟩ := position_covers i j hh
      exact h (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
    subst j
    simp [f, six_off]
  rw [← he, Finset.sum_image position_injective.injOn]
  simp only [f, six_on]

theorem deriv_six {f : ℝ → Slot → ℂ} {v : Slot → ℂ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun y => f y i) (v i) t) :
    HasDerivAt (fun y => sixArray (f y)) (sixArray v) t := by
  apply matrixDeriv_iff.mpr
  apply six_induction
  · intro i
    simp only [six_off]
    exact hasDerivAt_const _ _
  · intro s
    simp only [six_on]
    exact hf s

theorem regG_array (x : PureVector Slot) (ε : ℝ) :
    regG ε (sixArray x.amp) = g ((triangleState x).matrix + ε • (1 : CMatrix Tri)) := by
  rw [triangleState, pure_left]
  rfl

end StrongAdditivity
