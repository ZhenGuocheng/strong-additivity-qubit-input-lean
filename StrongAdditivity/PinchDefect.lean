import StrongAdditivity.PinchOrthogonal
import StrongAdditivity.WeightedAbsolute

/-! # The two unitary defects as exact weighted squares -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A}
    {r b : ℝ}

namespace Pinching
variable (P : Pinching A)

theorem defect_identity (hu : Xᴴ * X = 1) :
    weightedOne P.round (1 - (P.cut X)ᴴ * P.cut X) =
      HS ((X-P.cut X) * P.round)^2 := by
  have hc : P.round * (1 - (P.cut X)ᴴ * P.cut X) =
      (1 - (P.cut X)ᴴ * P.cut X) * P.round := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,← P.cut_adj,
      ← Matrix.mul_assoc,P.round_comm,Matrix.mul_assoc,P.round_comm,Matrix.mul_assoc]
  have hh : P.round.IsHermitian := P.round_adj
  have he : HS (X * P.round)^2 = HS P.round^2 := by
    rw [← weighted_identity hh,← hu,← weighted_two_sq hh,weightedTwo]
  have hp := P.cut_pythagoras (X*P.round)
  rw [P.cut_weighted P.cut_round,he,← Matrix.sub_mul] at hp
  rw [weighted_pos hh (P.contraction hu) hc,hp,← weighted_identity hh,
    show HS (P.cut X * P.round) = weightedTwo P.round (P.cut X) from rfl,
    weighted_two_sq hh,weightedTrace,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

theorem adjoint_defect (hu : X * Xᴴ = 1) :
    weightedOne P.round (1 - P.cut X * (P.cut X)ᴴ) =
      HS (P.round * (X-P.cut X))^2 := by
  have hh := P.defect_identity (X := Xᴴ) (by rw [Matrix.conjTranspose_conjTranspose,hu])
  rw [P.cut_adj,Matrix.conjTranspose_conjTranspose,← Matrix.conjTranspose_sub] at hh
  rw [hh,← HS_adj,Matrix.conjTranspose_mul,P.round_adj,Matrix.conjTranspose_conjTranspose]

theorem normal_defect (hl : Xᴴ * X = 1) (hr : X * Xᴴ = 1) :
    weightedOne P.round (commMat (P.cut X) (P.cut X)ᴴ) ≤
      HS ((X-P.cut X) * P.round)^2 + HS (P.round * (X-P.cut X))^2 := by
  have he : commMat (P.cut X) (P.cut X)ᴴ =
      (1 - (P.cut X)ᴴ * P.cut X) - (1 - P.cut X * (P.cut X)ᴴ) := by
    rw [commMat]; abel
  rw [← P.defect_identity hl,← P.adjoint_defect hr,he,weightedOne,Matrix.sub_mul,Matrix.sub_mul]
  exact traceNorm_diff _ _

end Pinching

end StrongAdditivity
