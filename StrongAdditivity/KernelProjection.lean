import StrongAdditivity.KernelCoefficient
import StrongAdditivity.GramSandwich

/-! # Kernel projections and the strict loss of kernel mass -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {W : CMatrix A}

theorem ker_herm (hx : X.IsHermitian) : (kerPart X).IsHermitian := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_adjoint,kerPart,frame_cfc (hermitian_frame hx),realDiag_adjoint]

theorem ker_idem (hx : X.IsHermitian) : kerPart X * kerPart X = kerPart X := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_mul,kerPart,frame_cfc (hermitian_frame hx),realDiag_mul]
  congr 1
  funext i
  split <;> simp

theorem mul_ker (hx : X.IsHermitian) : X * kerPart X = 0 := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_mul,kerPart,frame_cfc (hermitian_frame hx),hermitian_frame hx,realDiag_mul]
  have he : (fun i => hx.eigenvalues i * (if hx.eigenvalues i = 0 then (1:ℝ) else 0)) =
      (fun _ => 0) := by funext i; split <;> simp_all only [mul_one,mul_zero]
  rw [he]
  simp [realDiag,inFrame]

theorem ker_fix (hx : X.IsHermitian) : kerPart X * W = W ↔ X * W = 0 := by
  constructor
  · intro h
    rw [← h,← Matrix.mul_assoc,mul_ker hx,Matrix.zero_mul]
  have he : kerPart X = 1 - cfc (fun t : ℝ => t⁻¹) X * X := by
    apply inFrame_inj hx.eigenvectorUnitary
    rw [inFrame_sub,inFrame_one,inFrame_mul,kerPart,frame_cfc (hermitian_frame hx),
      frame_cfc (hermitian_frame hx),hermitian_frame hx,realDiag_mul]
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases hz : hx.eigenvalues i = 0 <;> simp [realDiag,hz]
    simp [realDiag,hi]
  intro h
  rw [he,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_zero,sub_zero]

omit [DecidableEq A] in
theorem sq_vanish (W : CMatrix A) : hsSq W = 0 ↔ W = 0 := by
  rw [← HS_sq,sq_eq_zero_iff,HS_zero_iff]

theorem ker_pair (hx : X.IsHermitian) (W : CMatrix A) :
    trPair (W*Wᴴ) (kerPart X) = hsSq W - hsSq ((1-kerPart X)*W) := by
  have he : (1-kerPart X)ᴴ * (1-kerPart X) = 1-kerPart X := by
    rw [conjTranspose_sub,conjTranspose_one,(ker_herm hx).eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,ker_idem hx,sub_self,sub_zero]
  rw [hsSq_left,he,trPair_comm (1-kerPart X) (W*Wᴴ),trPair_sub,
    show trPair (W*Wᴴ) 1 = hsSq W by rw [trPair,Matrix.mul_one,hsSq]]
  ring

theorem ker_pair_eq (hx : X.IsHermitian) (W : CMatrix A) :
    trPair (W*Wᴴ) (kerPart X) = hsSq W ↔ X * W = 0 := by
  rw [ker_pair hx,sub_eq_self,sq_vanish,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,
    eq_comm,ker_fix hx]

theorem ker_pair_lt (hx : X.IsHermitian) (hw : X * W ≠ 0) :
    trPair (W*Wᴴ) (kerPart X) < hsSq W := by
  apply lt_of_le_of_ne _ (mt (ker_pair_eq hx W).mp hw)
  rw [ker_pair hx]
  exact sub_le_self _ (hsSq_nonneg _)

theorem ker_le (hx : X.IsHermitian) : 0 ≤ kerPart X ∧ kerPart X ≤ 1 := by
  constructor
  · simpa only [(ker_herm hx).eq,ker_idem hx] using
      (posSemidef_self_mul_conjTranspose (kerPart X)).nonneg
  rw [← sub_nonneg]
  have hp := (posSemidef_self_mul_conjTranspose (1-kerPart X)).nonneg
  rwa [conjTranspose_sub,conjTranspose_one,(ker_herm hx).eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,ker_idem hx,sub_self,sub_zero] at hp

end StrongAdditivity.IntegralProbe
