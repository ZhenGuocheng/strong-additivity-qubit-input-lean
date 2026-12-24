import StrongAdditivity.CrossHyperplane

/-! # Unitary coordinates for the row and column alternative -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT RankSpace
open scoped ComplexOrder

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem ket_axis (u : PureVector B) :
    ∃ (L : BasisU B) (a : B), ∀ i, i ≠ a → ((L : CMatrix B) *ᵥ u.amp) i = 0 := by
  obtain ⟨a,ha⟩ := (spectrumLaw u.state).exists_pos
  let U := u.state.pos.isHermitian.eigenvectorUnitary
  have hm := (spectrumLaw u.state).ket_mem_mix (eigenket u.state) ha
  rw [spectral_mix] at hm
  have he : (unitaryColumn U a).state = u.state := pure_eq_of_mem hm
  have ht : u.amp ∈ supp (unitaryColumn U a).state := by rw [he]; exact ket_mem_supp _
  obtain ⟨c,hc⟩ := (mem_supp_pure _ _).mp ht
  have hcol : (unitaryColumn U a).amp = (U : CMatrix B) *ᵥ Pi.single a 1 :=
    (Matrix.mulVec_single_one (U : CMatrix B) a).symm
  refine ⟨star U,a,fun i hi => ?_⟩
  change (star (U : CMatrix B) *ᵥ u.amp) i = 0
  rw [← hc,hcol,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Unitary.coe_star_mul_self,
    Matrix.one_mulVec]
  simp [hi]

/-- Outside a fixed row and a fixed column all entries vanish simultaneously.
The two unitaries are independent of the vector in the subspace. -/
def UnitaryCross (K : Submodule ℂ (B × E → ℂ)) : Prop :=
  ∃ (L : BasisU B) (R : BasisU E) (a : B) (b : E), ∀ x ∈ K, ∀ i j, i ≠ a → j ≠ b →
    ((L : CMatrix B) * coeff x * (R : CMatrix E)ᵀ) i j = 0

theorem unitary_cross [Nonempty B] [Nonempty E] (K : Submodule ℂ (B × E → ℂ))
    (h : Cross (supportMatrix K)) : UnitaryCross K := by
  obtain ⟨u,v,_,_,he⟩ := cross_hyperplane K h
  obtain ⟨L,a,hl⟩ := ket_axis u
  obtain ⟨R,b,hr⟩ := ket_axis v
  refine ⟨L,R,a,b,fun x hx i j hi hj => ?_⟩
  have hj' : (R : CMatrix E) j ∈ (rowFunctional v).ker := by
    change v.amp ⬝ᵥ (R : CMatrix E) j = 0
    rw [dotProduct_comm]
    exact hr j hj
  obtain ⟨c,hc⟩ := he x hx _ hj'
  change (((L : CMatrix B) * coeff x) *ᵥ (R : CMatrix E) j) i = 0
  rw [← Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,Pi.smul_apply,hl i hi,smul_zero]

end StrongAdditivity
