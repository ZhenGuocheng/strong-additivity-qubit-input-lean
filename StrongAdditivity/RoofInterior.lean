import StrongAdditivity.Roof
import Mathlib.Analysis.Matrix.Order

/-! # Full-rank states are interior in the space of trace-one Hermitian matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped ComplexOrder MatrixOrder
variable {A : Type} [Fintype A] [DecidableEq A] {ρ : State A} {X : CMatrix A}
open scoped Matrix.Norms.L2Operator

theorem full_state_pos (hρ : ρ.matrix.rank = Fintype.card A) : ρ.matrix.PosDef := by
  apply ρ.pos.posDef_iff_isUnit.mpr
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective ρ.matrix.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact hρ

theorem shift_by_full (hρ : ρ.matrix.PosDef) (hx : X.IsHermitian) :
    ∃ t : ℝ, (t • ρ.matrix + X).PosDef := by
  let : Nonempty A := ρ.nonempty
  obtain ⟨r,hr,h⟩ : ∃ r > 0, algebraMap ℝ (CMatrix A) r ≤ ρ.matrix :=
    (CFC.exists_pos_algebraMap_le_iff ρ.matrix).2 fun _ hx => hρ.isStrictlyPositive.spectrum_pos hx
  have hm : -X ≤ ‖X‖ • (1 : CMatrix A) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa only [norm_neg] using IsSelfAdjoint.le_algebraMap_norm_self (-X)
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hx.neg)
  let b := ‖X‖ / r
  have hb : -X ≤ b • ρ.matrix := by
    apply hm.trans
    rw [Algebra.algebraMap_eq_smul_one] at h
    have he := smul_le_smul_of_nonneg_left h (show 0 ≤ b by unfold b; positivity)
    rwa [smul_smul,show b*r = ‖X‖ from div_mul_cancel₀ _ hr.ne'] at he
  have hh : 0 ≤ b • ρ.matrix + X := neg_le_iff_add_nonneg.mp hb
  refine ⟨1 + b,?_⟩
  rw [add_smul,one_smul,add_assoc]
  exact hρ.add_posSemidef (nonneg_iff_posSemidef.mp hh)

theorem state_from_pd [Nonempty A] (hx : X.PosDef) :
    ∃ t : ℝ, ∃ σ : State A, 0 < t ∧ X = t • σ.matrix := by
  have h : 0 < X.trace.re := (Complex.pos_iff.mp hx.trace_pos).1
  let σ : State A := ⟨X.trace.re⁻¹ • X,hx.posSemidef.smul (inv_pos.mpr h).le,by
    rw [Matrix.trace_smul,Complex.real_smul,Complex.ofReal_inv]
    have he : (X.trace.re : ℂ) = X.trace := by
      apply Complex.ext
      · rfl
      · exact (Complex.pos_iff.mp hx.trace_pos).2
    rw [he,inv_mul_cancel₀ hx.trace_pos.ne']⟩
  exact ⟨_,σ,h,(smul_inv_smul₀ h.ne' X).symm⟩

end StrongAdditivity
