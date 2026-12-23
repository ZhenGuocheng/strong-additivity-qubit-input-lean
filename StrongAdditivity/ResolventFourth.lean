import StrongAdditivity.TrialComplement
import StrongAdditivity.TraceMajorant

/-! # Fourth-power trace estimate for the Schur term -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

theorem resolvent_bound (hg : Zᴴ*Z ≤ r • (realDiag d * realDiag d)) (b : ℝ) (hz : 0 < z) :
    (resolvent d Z b z)ᴴ * resolvent d Z b z ≤ r • majorant d b z := by
  let P := invRoot d 1 z
  let Q := invRoot d b z
  have hp : Pᴴ = P := realDiag_adjoint _
  have hq : Qᴴ = Q := realDiag_adjoint _
  have h₁ : (√z • (P*Z))ᴴ * (√z • (P*Z)) ≤ Zᴴ*Z := by
    have hm : Zᴴ * (z • (P*P)) * Z ≤ Zᴴ * (1:CMatrix A) * Z :=
      conj_mono (order_root d hz) Z
    rw [conjTranspose_smul,star_trivial,conjTranspose_mul,hp,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt hz.le]
    simpa only [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul] using hm
  have h₂ := conj_mono (h₁.trans hg) Q
  rw [hq] at h₂
  conv_rhs at h₂ => rw [Matrix.mul_smul,Matrix.smul_mul]
  change (√z • (P*Z*Q))ᴴ * (√z • (P*Z*Q)) ≤ _
  rw [← Matrix.smul_mul]
  change (√z • (P*Z) * Q)ᴴ * (√z • (P*Z) * Q) ≤ r • (Q * (realDiag d * realDiag d) * Q)
  rw [conjTranspose_mul,hq]
  simpa only [Matrix.mul_assoc] using h₂

theorem fourth_bound (hg : Zᴴ*Z ≤ r • (realDiag d * realDiag d)) (b : ℝ) (hz : 0 < z) :
    let J := resolvent d Z b z
    ((J * Jᴴ)*(J * Jᴴ)).trace.re ≤ r^2 * ∑ i, major b ((d i)^2) z := by
  let J := resolvent d Z b z
  have he : ((J * Jᴴ)*(J * Jᴴ)).trace = ((Jᴴ*J)*(Jᴴ*J)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm J]
    simp only [Matrix.mul_assoc]
  change ((J * Jᴴ)*(J * Jᴴ)).trace.re ≤ _
  rw [he,← majorant_scale d b r hz]
  exact trace_sq_mono (posSemidef_conjTranspose_mul_self J).nonneg (resolvent_bound hg b hz)

end StrongAdditivity.Shear
