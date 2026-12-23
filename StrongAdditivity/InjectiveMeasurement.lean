import StrongAdditivity.EdgeSplit

/-! # Invariance of the measurement data when empty cells are inserted -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Injection
variable {I J T D F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  (f : I → J) (hf : Function.Injective f)

abbrev iso := ReferenceIsometry.ofInjective f hf

theorem on_range (v : I → ℂ) (i : I) :
    ((iso f hf).matrix *ᵥ v) (f i) = v i := by
  change (∑ k, (if f i = f k then (1:ℂ) else 0) * v k) = v i
  simp only [hf.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem off_range (v : I → ℂ) {j : J} (hj : j ∉ Set.range f) :
    ((iso f hf).matrix *ᵥ v) j = 0 := by
  change (∑ k, (if j = f k then (1:ℂ) else 0) * v k) = 0
  have hn (k) : j ≠ f k := fun h => hj ⟨k,h.symm⟩
  simp [hn]

theorem slice_on (y : PureVector (I × T)) (i : I) :
    slice ((iso f hf).applyPureVector y) (f i) = slice y i :=
  funext fun t => on_range f hf (fun k => y.amp (k,t)) i

theorem slice_off (y : PureVector (I × T)) {j : J} (hj : j ∉ Set.range f) :
    slice ((iso f hf).applyPureVector y) j = 0 :=
  funext fun t => off_range f hf (fun k => y.amp (k,t)) hj

theorem root (y : PureVector (I × T)) :
    rootKet (outcome ((iso f hf).applyPureVector y)) = liftKet (iso f hf) (rootKet (outcome y)) := by
  apply ket_ext
  funext j
  change (√(mass (slice ((iso f hf).applyPureVector y) j)) : ℂ) =
    ((iso f hf).matrix *ᵥ (rootKet (outcome y)).amp) j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [on_range,slice_on]
    rfl
  rw [off_range f hf _ hj,slice_off f hf y hj,(mass_zero_iff _).mpr rfl,Real.sqrt_zero,
    Complex.ofReal_zero]

theorem entropy_sum (y : PureVector (I × (D × F))) :
    retained ((iso f hf).applyPureVector y) = retained y := by
  symm
  unfold retained
  apply Fintype.sum_of_injective f hf
  · intro j hj
    have he : outcome ((iso f hf).applyPureVector y) j = 0 :=
      (mass_zero_iff _).mpr (slice_off f hf y hj)
    rw [he,zero_mul]
  · intro i
    have he : outcome ((iso f hf).applyPureVector y) (f i) = outcome y i :=
      congrArg mass (slice_on f hf y i)
    rw [he]
    simp only [branch,slice_on]

end Injection

end StrongAdditivity
