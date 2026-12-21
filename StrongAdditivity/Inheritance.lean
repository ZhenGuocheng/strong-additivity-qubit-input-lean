import StrongAdditivity.Mixture
import StrongAdditivity.Support

/-!
# Support inheritance under mixing

Only positive-weight components need lie in the support. No assumption on the
other components is used. Partial traces commute with the same mixture.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]

theorem Law.supp_le_mix (w : Law ι) (x : ι → State A) {i : ι} (hi : 0 < w i) :
    supp (x i) ≤ supp (w.mix x) := by
  apply supp_le_of_kernel
  intro y hy
  have h0 : star y ⬝ᵥ (w.mix x).matrix *ᵥ y = 0 := by rw [hy, dotProduct_zero]
  rw [mix_matrix, Matrix.sum_mulVec, dotProduct_sum] at h0
  have ht (j : ι) : 0 ≤ star y ⬝ᵥ (w j • (x j).matrix) *ᵥ y :=
    ((x j).pos.smul (w.nonneg j)).dotProduct_mulVec_nonneg y
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).mp h0 i (Finset.mem_univ i)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_zero] at h
  exact (x i).pos.dotProduct_mulVec_zero_iff.mp (h.resolve_left hi.ne')

theorem Law.ket_mem_mix (w : Law ι) (x : ι → PureVector A) {i : ι} (hi : 0 < w i) :
    (x i).amp ∈ supp (w.mix fun j => (x j).state) :=
  w.supp_le_mix (fun j => (x j).state) hi (ket_mem_supp (x i))

theorem Law.eligible_left (w : Law ι) {C : Type} [Fintype C] [DecidableEq C]
    (x : ι → State ((A × B) × C)) (h : Eligible (w.mix x).marginalA)
    {i : ι} (hi : 0 < w i) : Eligible (x i).marginalA := by
  rw [mix_marginalA] at h
  exact h.of_subset (w.supp_le_mix (fun j => (x j).marginalA) hi)

theorem Law.exists_pos (w : Law ι) : ∃ i, 0 < w i := by
  by_contra! h
  have he := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => (h i).antisymm (w.nonneg i))
  exact one_ne_zero (w.sum.symm.trans he)

theorem exists_ket_mem (ρ : State A) : ∃ x : PureVector A, x.amp ∈ supp ρ := by
  obtain ⟨i, hi⟩ := (spectrumLaw ρ).exists_pos
  exact ⟨eigenket ρ i, by
    have h := (spectrumLaw ρ).ket_mem_mix (eigenket ρ) hi
    rwa [spectral_mix] at h⟩

theorem supp_pure_le {K : Submodule ℂ (A → ℂ)} {x : PureVector A} (h : x.amp ∈ K) :
    supp x.state ≤ K := by
  intro y hy
  obtain ⟨c, rfl⟩ := (mem_supp_pure x y).mp hy
  exact K.smul_mem c h

theorem state_eq_of_supp_le_pure {ρ : State A} {x : PureVector A}
    (h : supp ρ ≤ supp x.state) : ρ = x.state := by
  let w := spectrumLaw ρ
  let p := fun j => (eigenket ρ j).state
  have he : w.mix p = ρ := spectral_mix ρ
  calc
    ρ = w.mix p := he.symm
    _ = w.mix (fun _ => x.state) := by
      apply State.ext
      rw [Law.mix_matrix, Law.mix_matrix]
      apply Finset.sum_congr rfl
      intro i _
      rcases (w.nonneg i).eq_or_lt with hi | hi
      · simp [← hi]
      have hm := w.ket_mem_mix (eigenket ρ) hi
      change (eigenket ρ i).amp ∈ supp (w.mix p) at hm
      rw [he] at hm
      rw [show p i = x.state from pure_eq_of_mem (h hm)]
    _ = x.state := w.mix_const _

theorem pure_of_rank_le_one (ρ : State A) (hr : ρ.matrix.rank ≤ 1) :
    ∃ x : PureVector A, ρ = x.state := by
  obtain ⟨x, hx⟩ := exists_ket_mem ρ
  have hpos : 0 < Module.finrank ℂ (supp x.state) := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have h := Submodule.finrank_eq_zero.mp hzero
    have hz : x.amp = 0 := by
      have hm := ket_mem_supp x
      rwa [h, Submodule.mem_bot] at hm
    have he := ket_norm x
    simp [hz] at he
  have hs : supp x.state = supp ρ :=
    Submodule.eq_of_le_of_finrank_le (supp_pure_le hx) (hr.trans hpos)
  exact ⟨x, state_eq_of_supp_le_pure hs.ge⟩

end StrongAdditivity
