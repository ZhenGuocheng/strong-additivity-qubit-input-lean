import StrongAdditivity.SchurQuadratic
import StrongAdditivity.SchurTest
import StrongAdditivity.DisjointBands
import StrongAdditivity.KernelProfile

/-! # The dimension-free full gradient bound by the Schur test -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

def gradConst (b : ℝ) := 16 * (2*b) * schurConst

theorem gradConst_pos (hb : 0 < b) : 0 < gradConst b :=
  mul_pos (by positivity) schurConst_pos

theorem gradient_bound (hx : X.PosDef) (he : 0 ≤ E) (hb : 0 ≤ b)
    (h : PhaseBound X (gradient X E) b) :
    gradient X E ≤ gradConst b • (1 : CMatrix A) := by
  let U := hx.isHermitian.eigenvectorUnitary
  let d := hx.isHermitian.eigenvalues
  have hf : inFrame U X = realDiag d := hermitian_frame hx.isHermitian
  have ht := gradient_nonneg hx he
  have hd : ∀ i, 0 < d i := hx.eigenvalues_pos
  have hc := h.band hx ht hf hd (by norm_num : (2:ℝ)/3 ≤ 4/5) hb
  obtain ⟨s,p,hu,hp⟩ := partition_bands U d hd
  let P := fun i => cut U (p i)
  have hp' : ∀ i ∈ s, (P i)ᴴ = P i ∧ P i * P i = P i :=
    fun i _ => ⟨cut_adjoint _ _,cut_idem _ _⟩
  apply scalar_of_tests ht
  intro Y
  let x := fun i => HS (P i * Y)
  have hx' := hx.posSemidef.nonneg
  obtain ⟨hi,hr⟩ := gradient_resolvent hx he (posSemidef_self_mul_conjTranspose Y).nonneg
  obtain ⟨hj,hk⟩ := schur_integral (x := x) (fun i => HS_nonneg _) s
  have h₀ : 0 ≤ 16*(2*b) := by positivity
  have hl (z : ℝ) (hz : 0 < z) :
      trPair (Y*Yᴴ) (kernel X E z) ≤ 16*(2*b) * (∑ i ∈ s, profile (edge i) z * x i) ^ 2 :=
    block_quadratic Y (kernel_nonneg hx' he hz) h₀ hp' hu
      (fun i _ => (profile_pos (edge_pos i) hz).le)
      (fun i _ => kernel_profile hx he hf (edge_pos i) (hp i) (by positivity) hz hc)
  rw [← hr]
  refine (setIntegral_mono_on hi (hj.const_mul (16*(2*b))) measurableSet_Ioi hl).trans ?_
  rw [integral_const_mul,gradConst,mul_assoc _ schurConst]
  have hm : ∑ i ∈ s, x i ^ 2 = hsSq Y := split_mass Y hp' hu
  rw [hm] at hk
  exact mul_le_mul_of_nonneg_left hk h₀

end StrongAdditivity.IntegralProbe
