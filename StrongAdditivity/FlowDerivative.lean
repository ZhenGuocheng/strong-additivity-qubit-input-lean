import StrongAdditivity.FrequencyFlow

/-! # Differentiating a unitary exponential along a real path -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {L : CMatrix A}
  {f : ℝ → ℝ} {r s : ℝ}

theorem deriv_wave (hf : HasDerivAt f r s) (x : ℝ) : HasDerivAt (fun y => wave (f y) x)
    ((Complex.I * r) * (x * wave (f s) x)) s := by
  have h := ((hf.mul_const x).ofReal_comp.const_mul Complex.I).cexp
  convert h using 1 <;> simp [wave]
  ring

theorem deriv_flow (hl : L.IsHermitian) (hf : HasDerivAt f r s) :
    HasDerivAt (fun y => flow L (f y)) ((Complex.I * r) • (L * flow L (f s))) s := by
  let U := hl.eigenvectorUnitary
  let d := hl.eigenvalues
  let v := fun y i => wave (f y) (d i)
  let z := Complex.I * r
  let g := fun i => z * (d i * v s i)
  have hd : HasDerivAt (fun y => diagonal (v y)) (diagonal g) s := by
    apply matrixDeriv_iff.mpr
    intro i j
    by_cases he : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact deriv_wave hf _
    · simp only [Matrix.diagonal_apply_ne _ he]
      exact hasDerivAt_const _ _
  have he (y : ℝ) : flow L (f y) = outFrame U (diagonal (v y)) := by
    apply inFrame_inj U
    rw [in_out_frame]
    exact flow_diag (hermitian_frame hl) _
  have hg : z • (L * flow L (f s)) = outFrame U (diagonal g) := by
    apply inFrame_inj U
    rw [inFrame_smul,inFrame_mul,in_out_frame,
      show inFrame U (flow L (f s)) = diagonal (v s) from flow_diag (hermitian_frame hl) _,
      show inFrame U L = realDiag d from hermitian_frame hl,realDiag,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [g,h]
  rw [hg,funext he]
  exact (hd.const_mul (U : CMatrix A)).mul_const _

theorem hs_left (hl : L.IsHermitian) (t : ℝ) (M : CMatrix A) :
    HS (flow L t * M) = HS M := by
  rw [HS_sqrt,HS_sqrt,← HS_sq,← HS_sq,← ip_self,← ip_self,ip_left,
    ← Matrix.mul_assoc,(flow_unit hl t).1,Matrix.one_mul]

theorem hs_right (hl : L.IsHermitian) (t : ℝ) (M : CMatrix A) :
    HS (M * flow L t) = HS M := by
  rw [← HS_adj,Matrix.conjTranspose_mul,flow_adj hl,hs_left hl,HS_adj]

end StrongAdditivity.Frequency
