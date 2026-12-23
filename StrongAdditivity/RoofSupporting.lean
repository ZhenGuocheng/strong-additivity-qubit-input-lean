import StrongAdditivity.RoofCone
import StrongAdditivity.RoofInterior

/-! # A supporting affine functional for the roof at a full-rank state -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped ComplexOrder MatrixOrder
variable {A : Type} [Fintype A] [DecidableEq A] {ρ : State A} {X : CMatrix A}
variable {g : PureVector A → ℝ}

theorem roofCone_line (hg : Continuous g) (ρ : State A)
    (t r : ℝ) (h : (t • ρ.matrix,r) ∈ roofCone g ρ) :
    t * roof g ρ ≤ r := by
  obtain ⟨v,p,hv,hp,hx,hr⟩ := h
  change selfPart (t • ρ.matrix) = v • p.1 at hx
  change v*p.2 ≤ r at hr
  rw [map_smul,selfPart_state] at hx
  obtain ⟨σ,hσ⟩ := hull_state hp
  have he := congrArg traceRe hx
  rw [map_smul,map_smul,← hσ,traceRe_state,traceRe_state] at he
  simp only [smul_eq_mul,mul_one] at he
  subst t
  rcases hv.eq_or_lt with hv|hv
  · rwa [← hv,zero_mul] at hr ⊢
  have hd : ρ.matrix = p.1 := (smul_right_injective _ hv.ne') hx
  have hm : p.2 ∈ costs g ρ := by
    change (ρ.matrix,p.2) ∈ graphHull g
    rwa [hd,Prod.mk.eta]
  exact (mul_le_mul_of_nonneg_left (roof_le hg hm) hv.le).trans hr

theorem roofCone_interior (hg : Continuous g) (hρ : ρ.matrix.PosDef) (Y : CMatrix A) :
    ∃ t r : ℝ, (t • ρ.matrix + Y,r) ∈ roofCone g ρ := by
  let : Nonempty A := ρ.nonempty
  obtain ⟨t,ht⟩ := shift_by_full hρ (selfPart_herm Y)
  obtain ⟨b,σ,hb,he⟩ := state_from_pd ht
  refine ⟨t,b*roof g σ,b,(σ.matrix,roof g σ),hb.le,roof_mem hg σ,?_,le_rfl⟩
  change selfPart (t • ρ.matrix + Y) = b • σ.matrix
  rwa [map_add,map_smul,selfPart_state]

/-- A single real linear test realizes the convex roof at the specified
full-rank state. A multiple of the trace incorporates its affine constant. -/
theorem roof_support (hg : Continuous g) (hρ : ρ.matrix.rank = Fintype.card A) :
    ∃ L : CMatrix A →ₗ[ℝ] ℝ, L ρ.matrix = roof g ρ ∧
      ∀ σ : State A, L σ.matrix ≤ roof g σ := by
  obtain ⟨L,hl,hd⟩ := support_cone (roofCone g ρ) ρ.matrix (roof g ρ) traceRe (traceRe_state ρ)
    (roofCone_line hg ρ) (roofCone_interior hg (full_state_pos hρ))
  refine ⟨L,hl,fun σ => hd _ _ ⟨1,(σ.matrix,roof g σ),zero_le_one,roof_mem hg σ,?_,?_⟩⟩
  · change selfPart σ.matrix = (1:ℝ) • σ.matrix
    rw [selfPart_state,one_smul]
  · exact (one_mul (roof g σ)).le

end StrongAdditivity
