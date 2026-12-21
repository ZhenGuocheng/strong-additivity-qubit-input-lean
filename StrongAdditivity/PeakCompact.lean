import StrongAdditivity.PeakTail
import StrongAdditivity.ScoreContinuous

/-! # Compactness and attainment under a Gram floor -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable (I D F : Type) [Fintype I] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem isClosed_gramDomain (δ : ℝ) : IsClosed (gramDomain I D F δ) := by
  have he : {Y : I → Matrix D F ℂ | GramFloor δ Y} =
      ⋂ i, {Y : I → Matrix D F ℂ | δ • (1 : CMatrix D) ≤ Y i * (Y i)ᴴ ∧
          δ • (1 : CMatrix F) ≤ (Y i)ᴴ * Y i} := by
    ext Y
    simp [GramFloor]
  refine (isClosed_le continuous_mass_blocks continuous_const).inter ?_
  change IsClosed {Y : I → Matrix D F ℂ | GramFloor δ Y}
  rw [he]
  apply isClosed_iInter
  intro i
  have hi : Continuous (fun Y : I → Matrix D F ℂ => Y i) := continuous_apply i
  have hl := isClosed_le (continuous_const (y := δ • (1 : CMatrix D))) (hi.matrix_mul hi.matrix_conjTranspose)
  have hr := isClosed_le (continuous_const (y := δ • (1 : CMatrix F))) (hi.matrix_conjTranspose.matrix_mul hi)
  exact hl.inter hr

theorem isCompact_gramDomain (δ : ℝ) : IsCompact (gramDomain I D F δ) := by
  let _ : ProperSpace (I → Matrix D F ℂ) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : I → Matrix D F ℂ) 2).of_isClosed_subset
    (isClosed_gramDomain I D F δ)
  intro Y hY
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  have h := (hsSq_le_mass Y i).trans hY.1
  rw [← HS_sq] at h
  change HS (Y i) ≤ 2
  nlinarith

namespace Regulation
variable {I D F} {B E : Type} [Fintype B] [DecidableEq B] [Fintype E]
    (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ)

theorem attain {δ : ℝ} {N : ℕ} {Y : I → Matrix D F ℂ} (hy : Y ∈ gramDomain I D F δ) :
    ∃ Z ∈ gramDomain I D F δ, u.adjusted K C c N Y ≤ u.adjusted K C c N Z ∧
    ∀ W ∈ gramDomain I D F δ, u.adjusted K C c N W ≤ u.adjusted K C c N Z := by
  obtain ⟨Z,hZ,h⟩ := (isCompact_gramDomain I D F δ).exists_isMaxOn ⟨Y,hy⟩
    (u.continuous_adjusted K C c N).continuousOn
  exact ⟨Z,hZ,h hy,fun _ hw => h hw⟩

end Regulation
end StrongAdditivity
