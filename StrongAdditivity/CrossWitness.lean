import StrongAdditivity.Classification
import StrongAdditivity.Phases

/-! # A rank-one element in a three-dimensional row and column space -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

theorem rank_pos_of_vector {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    {v : A × B → ℂ} (hv : v ≠ 0) : 0 < schmidtRank v := by
  apply Nat.pos_of_ne_zero
  intro h
  have he : (coeff v).mulVecLin.range = ⊥ := Submodule.finrank_eq_zero.mp h
  apply hv
  funext p
  have hm : (coeff v).col p.2 ∈ (coeff v).mulVecLin.range :=
    ⟨Pi.single p.2 1, Matrix.mulVec_single_one _ _⟩
  rw [he,Submodule.mem_bot] at hm
  exact congrFun hm p.1

/-- The factorized form allows arbitrary local changes of basis. -/
theorem cross_rank_one (K : Submodule ℂ (Tri × Tri → ℂ)) (hd : Module.finrank ℂ K = 3)
    (hc : RankSpace.Cross (supportMatrix K)) :
    ∃ v ∈ K, v ≠ 0 ∧ schmidtRank v = 1 := by
  obtain ⟨l,r,h⟩ := hc
  by_contra hn
  have high (z : K) (hr : (supportMatrix K z).rank ≤ 1) : z = 0 := by
    by_contra hz
    have hv : z.val ≠ 0 := fun he => hz (Subtype.ext he)
    exact hn ⟨z.val,z.property,hv,hr.antisymm (rank_pos_of_vector hv)⟩
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℂ K by omega)
  obtain ⟨a,b,hb⟩ := h u
  have hl : ∃ i, l i ≠ 0 := by
    by_contra! he
    apply hu
    apply high
    have ht : supportMatrix K u = vecMulVec a r := by
      ext i j
      rw [hb,he,zero_mul,zero_add]
      rfl
    rw [ht]
    exact rank_vecMulVec_le _ _
  have hr : r ≠ 0 := by
    intro he
    apply hu
    apply high
    have ht : supportMatrix K u = vecMulVec l b := by
      ext i j
      rw [hb,he,Pi.zero_apply,mul_zero,add_zero]
      rfl
    rw [ht]
    exact rank_vecMulVec_le _ _
  obtain ⟨i,hi⟩ := hl
  let R : K →ₗ[ℂ] (Tri → ℂ) := {
    toFun z := supportMatrix K z i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hz (z : K) (c : ℂ) (he : R z = c • r) : z = 0 := by
    obtain ⟨m,s,hs⟩ := h z
    apply high
    have ht : supportMatrix K z = vecMulVec (fun k => l k * ((c - m i) / l i) + m k) r := by
      ext k j
      have hh : supportMatrix K z i j = c * r j := congrFun he j
      rw [hs] at hh
      rw [hs,vecMulVec_apply]
      field_simp
      linear_combination l k * hh
    rw [ht]
    exact rank_vecMulVec_le _ _
  have hin : Function.Injective R := by
    intro z w he
    apply sub_eq_zero.mp
    exact hz _ 0 (by rw [map_sub,he,sub_self,zero_smul])
  have hout : Function.Surjective R := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hin
    rw [hd,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨z,hz'⟩ := hout r
  have ht := hz z 1 (by rw [hz',one_smul])
  exact hr (hz'.symm.trans (by rw [ht,map_zero]))

end StrongAdditivity.Qutrit
