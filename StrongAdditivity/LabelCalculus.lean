import StrongAdditivity.ProbeCorners
import StrongAdditivity.DifferentialEntries

/-! # Functional calculus and log resolvents on diagonal label blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}
variable {f : Bool → CMatrix A}

omit [Fintype A] in
theorem label_unit : labelOp (fun _ : Bool => (1 : CMatrix A)) = 1 := by
  ext ⟨b,i⟩ ⟨e,j⟩
  cases b <;> cases e <;> simp [labelOp,Matrix.one_apply]

theorem label_cfc (h : ∀ b, (f b).IsHermitian) (g : ℝ → ℝ) :
    cfc g (labelOp f) = labelOp (fun i => cfc g (f i)) := by
  let V := fun i => ((h i).eigenvectorUnitary : CMatrix A)
  have hu := labelOp_isometry (M := V) (fun i => (h i).eigenvectorUnitary.2.1)
  let U : BasisU (Bool × A) := ⟨labelOp V,Unitary.mem_iff.mpr ⟨hu,mul_eq_one_comm.mp hu⟩⟩
  have hh {M : Bool → CMatrix A} {d : Bool → A → ℝ}
      (he : ∀ i, inFrame (h i).eigenvectorUnitary (M i) = realDiag (d i)) :
      inFrame U (labelOp M) = realDiag (fun x => d x.1 x.2) := by
    change (labelOp V)ᴴ * labelOp M * labelOp V = _
    rw [labelOp_adj,labelOp_mul,labelOp_mul]
    have hl (i) : (V i)ᴴ * M i * V i = realDiag (d i) := he i
    simp_rw [hl]
    ext ⟨b,x⟩ ⟨e,y⟩
    by_cases h' : b = e <;> simp [labelOp,realDiag,h',Matrix.diagonal_apply]
  apply inFrame_inj U
  rw [frame_cfc (hh (fun i => hermitian_frame (h i)) (d := fun i => (h i).eigenvalues))]
  exact (hh (M := fun i => cfc g (f i)) (d := fun i j => g ((h i).eigenvalues j))
    (fun i => frame_cfc (hermitian_frame (h i)) g)).symm

theorem label_posDef (h : ∀ b, (f b).PosDef) : (labelOp f).PosDef := by
  have hm := labelOp_mono (N := fun _ => 0) (fun i => (h i).posSemidef.nonneg)
  rw [show labelOp (fun _ : Bool => (0 : CMatrix A)) = 0 by ext; simp [labelOp]] at hm
  exact (nonneg_iff_posSemidef.mp hm).posDef_iff_isUnit.mpr (unit_labels (fun i => (h i).isUnit))

theorem label_res (h : ∀ b, (f b).PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    logRes (labelOp f) t = labelOp (fun i => logRes (f i) t) := by
  have hb : logBlend (labelOp f) t = labelOp (fun i => logBlend (f i) t) := by
    unfold logBlend
    conv_lhs => rw [← label_unit]
    ext ⟨b,i⟩ ⟨e,j⟩
    cases b <;> cases e <;> simp [labelOp]
  unfold logRes
  apply Matrix.inv_eq_left_inv
  rw [hb,labelOp_mul]
  simp_rw [fun i => pd_inv_mul (logBlend_pd (h i) ht)]
  exact label_unit

end StrongAdditivity.IntegralProbe
