import StrongAdditivity.GlobalComparison
import StrongAdditivity.TranslatedFlow
import StrongAdditivity.CommutatorTrace

/-! # The spectral coordinates for the simultaneous commutator estimates -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}

theorem frame_undo {D : Type} [Fintype D] [DecidableEq D] (U V : BasisU D) (X : CMatrix D) :
    inFrame (U⁻¹ * V) (inFrame U X) = inFrame V X := by
  have he : ((U⁻¹ * V : BasisU D) : CMatrix D) = star (U : CMatrix D) * (V : CMatrix D) := rfl
  simp only [inFrame,he,star_mul,star_star,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : CMatrix D) (star _),U.2.2,Matrix.one_mul,
    ← Matrix.mul_assoc (U : CMatrix D) (star _),U.2.2,Matrix.one_mul]

namespace TreeFrame
variable (T : w.TreeFrame v)

def basis (i : I) (j : ℕ) := ((T.unit i).basis j)⁻¹ * eigU (w.block i j)

def logs (w : u.Samples K C) (i : I) (j : ℕ) (k : w.Sizes j) :=
  Real.log (eigD (w.block i j) k)

theorem root_diag (i : I) (j : ℕ) :
    inFrame (T.basis i j) (T.H i j) = realDiag (fun k => √(eigD (w.block i j) k)) := by
  rw [T.H_frame,basis,frame_undo,eig_root (w.block_unit i j)]

theorem flow_diag (i : I) (τ : ℕ → ℝ) (j : ℕ) :
    inFrame (T.basis i j) (T.flowAt i τ j) =
      diagonal (fun k => wave (τ j) (logs w i j k)) := by
  have he : T.flowAt i τ j = inFrame ((T.unit i).basis j) (powers (w.block i) τ j) := by
    rw [flowAt,seqConj,seqAdj_adj]
    rfl
  rw [he,basis,frame_undo]
  exact eig_flow (w.block i j) (τ j)

theorem H_hs (i : I) (j : ℕ) : HS (T.H i j) = HS (w.block i j) := by
  rw [T.H_frame,← hs_root (w.block i j)]
  apply (sq_eq_sq₀ (HS_nonneg _) (HS_nonneg _)).mp
  rw [← ip_self,frame_ip,ip_self]

end TreeFrame

end StrongAdditivity.Regulation.Samples
