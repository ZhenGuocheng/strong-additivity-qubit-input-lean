import StrongAdditivity.RankUpdate
import StrongAdditivity.ActiveGap

/-! # The common kernel and the spectral gap on a link interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem ker_inclusion (h : X.IsHermitian) (k : Y.IsHermitian)
    (hle : Y.mulVecLin.ker ≤ X.mulVecLin.ker) :
    kerPart X * kerPart Y = kerPart Y := by
  apply (ker_fix h).mpr
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec]
  apply hle
  change Y *ᵥ kerPart Y *ᵥ v = 0
  rw [Matrix.mulVec_mulVec,mul_ker k,Matrix.zero_mulVec]

theorem same_kernel (h : X.IsHermitian) (k : Y.IsHermitian)
    (he : X.mulVecLin.ker = Y.mulVecLin.ker) : kerPart X = kerPart Y := by
  have hh := congrArg Matrix.conjTranspose (ker_inclusion k h he.le)
  rw [conjTranspose_mul,(ker_herm h).eq,(ker_herm k).eq] at hh
  exact hh.symm.trans (ker_inclusion h k he.ge)

theorem window_gap (hx : 0 ≤ X) (ht : 0 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℝ, 1/2 ≤ r →
      kerPart (X+r • T) = kerPart (X+(1/2:ℝ) • T) ∧
      δ • activePart (X+r • T) ≤ X+r • T := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hh := add_nonneg hx (smul_nonneg hp.le ht)
  obtain ⟨δ,h₀,hδ,hg,_⟩ := active_gap hh
  refine ⟨δ,h₀,hδ,?_⟩
  intro r hr
  have hk := add_nonneg hx (smul_nonneg (hp.le.trans hr) ht)
  have he := same_kernel (nonneg_iff_posSemidef.mp hk).isHermitian
    (nonneg_iff_posSemidef.mp hh).isHermitian
    ((ker_update hx ht (hp.trans_le hr)).trans (ker_update hx ht hp).symm)
  refine ⟨he,?_⟩
  rw [activePart,he]
  exact hg.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right hr ht))

end StrongAdditivity.IntegralProbe
