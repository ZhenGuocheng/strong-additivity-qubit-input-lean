import StrongAdditivity.SupportDirections
import Mathlib.Analysis.Convex.KreinMilman

/-! # Compact slices of the density matrices by real affine constraints -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped ComplexOrder MatrixOrder

variable {A I : Type} [Fintype A] [DecidableEq A]

def stateSlice (L : CMatrix A →ₗ[ℝ] (I → ℝ)) (ρ : State A) : Set (CMatrix A) :=
  {X | X.PosSemidef ∧ X.trace = 1 ∧ L X = L ρ.matrix}

theorem self_mem_slice (L : CMatrix A →ₗ[ℝ] (I → ℝ)) (ρ : State A) :
    ρ.matrix ∈ stateSlice L ρ := ⟨ρ.pos, ρ.trace_eq_one, rfl⟩

theorem slice_compact (L : CMatrix A →ₗ[ℝ] (I → ℝ)) (ρ : State A) :
    IsCompact (stateSlice L ρ) := by
  have he : stateSlice L ρ = Set.range (State.matrix (a := A)) ∩ {X | L X = L ρ.matrix} := by
    ext X
    constructor
    · rintro ⟨hp, ht, hl⟩
      exact ⟨⟨⟨X, hp, ht⟩, rfl⟩, hl⟩
    · rintro ⟨⟨σ, rfl⟩, hl⟩
      exact ⟨σ.pos, σ.trace_eq_one, hl⟩
  rw [he]
  exact (isCompact_range State.continuous_matrix).inter_right
    (isClosed_eq L.continuous_of_finiteDimensional continuous_const)

theorem slice_convex (L : CMatrix A →ₗ[ℝ] (I → ℝ)) (ρ : State A) :
    Convex ℝ (stateSlice L ρ) := by
  rintro M ⟨hM, hm, hml⟩ N ⟨hN, hn, hnl⟩ a b ha hb hab
  refine ⟨(hM.smul ha).add (hN.smul hb), ?_, ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hm, hn,
      ← add_smul, hab, one_smul]
  · rw [map_add, map_smul, map_smul, hml, hnl, ← add_smul, hab, one_smul]

theorem not_extreme_of_perturbation (L : CMatrix A →ₗ[ℝ] (I → ℝ)) (ρ : State A) {X H : CMatrix A}
    (hx : X ∈ stateSlice L ρ) (hh : H ≠ 0) (ht : H.trace = 0) (hl : L H = 0)
    {t : ℝ} (hp : 0 < t) (h1 : (X + t • H).PosSemidef) (h2 : (X - t • H).PosSemidef) :
    X ∉ extremePoints ℝ (stateSlice L ρ) := by
  have ha : X + t • H ∈ stateSlice L ρ := by
    refine ⟨h1, ?_, ?_⟩
    · rw [Matrix.trace_add, Matrix.trace_smul, ht, smul_zero, add_zero, hx.2.1]
    · rw [map_add, map_smul, hl, smul_zero, add_zero, hx.2.2]
  have hb : X - t • H ∈ stateSlice L ρ := by
    refine ⟨h2, ?_, ?_⟩
    · rw [Matrix.trace_sub, Matrix.trace_smul, ht, smul_zero, sub_zero, hx.2.1]
    · rw [map_sub, map_smul, hl, smul_zero, sub_zero, hx.2.2]
  intro he
  have he' := he.2 ha hb (mem_openSegment_add_sub X (t • H))
  exact (smul_ne_zero hp.ne' hh) (add_eq_left.mp he')

end StrongAdditivity
