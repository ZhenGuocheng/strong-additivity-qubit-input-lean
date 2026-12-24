import StrongAdditivity.CrossReduction

/-! # A hyperplane carried into a line by every member of the support -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def rowFunctional (v : PureVector E) : (E → ℂ) →ₗ[ℂ] ℂ where
  toFun y := v.amp ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem amp_ne_zero (u : PureVector B) : u.amp ≠ 0 := by
  intro h
  have hz := (mass_zero_iff _).mpr h
  rw [mass_ket] at hz
  exact one_ne_zero hz

theorem row_codimension (v : PureVector E) :
    Module.finrank ℂ (rowFunctional v).ker + 1 = Fintype.card E := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (amp_ne_zero v)
  have h : (rowFunctional v).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    refine ⟨Pi.single i (z / v.amp i),?_⟩
    change v.amp ⬝ᵥ Pi.single i (z / v.amp i) = z
    rw [dotProduct_single,mul_div_cancel₀ _ hi]
  have ht := (rowFunctional v).finrank_range_add_finrank_ker
  rw [h,finrank_top,Module.finrank_self,Module.finrank_pi,add_comm] at ht
  exact ht

theorem cross_hyperplane [Nonempty B] [Nonempty E] (K : Submodule ℂ (B × E → ℂ))
    (h : Cross (supportMatrix K)) :
    ∃ (u : PureVector B) (v : PureVector E),
      Module.finrank ℂ (Submodule.span ℂ {u.amp}) = 1 ∧
      Module.finrank ℂ (rowFunctional v).ker + 1 = Fintype.card E ∧
      ∀ x ∈ K, ∀ y ∈ (rowFunctional v).ker, ∃ c : ℂ, coeff x *ᵥ y = c • u.amp := by
  obtain ⟨u,v,hh⟩ := normalize_cross K h
  refine ⟨u,v,finrank_span_singleton (amp_ne_zero u),row_codimension v,?_⟩
  intro x hx y hy
  obtain ⟨m,s,he⟩ := hh x hx
  have ht : coeff x = vecMulVec u.amp s + vecMulVec m v.amp := Matrix.ext he
  change v.amp ⬝ᵥ y = 0 at hy
  refine ⟨s ⬝ᵥ y,?_⟩
  rw [ht,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hy]
  funext i
  change u.amp i * (s ⬝ᵥ y) + m i * 0 = (s ⬝ᵥ y) * u.amp i
  ring

end StrongAdditivity
