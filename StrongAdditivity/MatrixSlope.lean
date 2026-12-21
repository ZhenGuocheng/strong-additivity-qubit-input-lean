import StrongAdditivity.XLogX
import Mathlib.Analysis.Calculus.DSlope

/-! # Entrywise derivatives and local continuity for self-adjoint matrix functions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem matrixLimit_iff {T : Type} {l : Filter T} {M : T → Matrix A B ℂ} {X : Matrix A B ℂ} :
    Tendsto M l (𝓝 X) ↔ ∀ i j, Tendsto (fun y => M y i j) l (𝓝 (X i j)) := by
  have h (N : T → A → B → ℂ) (Y : A → B → ℂ) : Tendsto N l (𝓝 Y) ↔
      ∀ i j, Tendsto (fun y => N y i j) l (𝓝 (Y i j)) := by
    simp only [tendsto_pi_nhds]
  exact h M X

omit [DecidableEq A] in
theorem matrixDeriv_iff {M : ℝ → Matrix A B ℂ} {X : Matrix A B ℂ} {x : ℝ} :
    HasDerivAt M X x ↔ ∀ i j, HasDerivAt (fun y => M y i j) (X i j) x := by
  simp only [hasDerivAt_iff_tendsto_slope, matrixLimit_iff]
  rfl

theorem spectrum_positive {X : CMatrix A} (h : X.PosDef) :
    spectrum ℝ X ⊆ Set.Ioi 0 := by
  rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  exact h.eigenvalues_pos i

theorem cfc_cont_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    {M : ℝ → CMatrix A} {x : ℝ} (hc : ContinuousAt M x) (h : (M x).PosDef)
    (hs : ∀ᶠ y in 𝓝 x, (M y).IsHermitian) :
    ContinuousAt (fun y => cfc f (M y)) x := by
  obtain ⟨S, ⟨hS, hK⟩, hsub⟩ :=
    (spectrum.isCompact (𝕜 := ℝ) (M x)).nhdsSet_basis_isCompact.mem_iff.mp
      (isOpen_Ioi.mem_nhdsSet.mpr (spectrum_positive h))
  have hN := (upperHemicontinuous_spectrum ℝ (CMatrix A)).upperHemicontinuousAt (M x) S hS
  exact hc.cfc (p := IsSelfAdjoint) hK f ((hc.eventually hN).mono fun _ ha =>
    subset_of_mem_nhdsSet ha) (hs.mono fun _ ha => ha.isSelfAdjoint) (hf.mono hsub)

end StrongAdditivity
