import StrongAdditivity.PairCoordinates
import StrongAdditivity.LogFrequency
import StrongAdditivity.RepairFixedPoint

/-! # Singular coordinates for an invertible square matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X : CMatrix A}

structure SquareFrame (X : CMatrix A) where
  U : BasisU A
  V : BasisU A
  x : A → ℝ
  pos : ∀ i, 0 < x i
  diag : mixed U V X = realDiag x

namespace SquareFrame

def ofUnit (h : IsUnit X) : SquareFrame X := by
  have he : Nonempty (SquareFrame X) := by
    obtain ⟨U,V,x,hx,hh⟩ := thin_factor X (Matrix.rank_of_isUnit X h)
    refine ⟨⟨isoUnitary U,V,x,hx,?_⟩⟩
    have hu : X = unmixed (isoUnitary U) V (realDiag x) := hh
    rw [hu,mixed_unmixed]
  exact he.some

variable (F : SquareFrame X)

def logs (i : A) := Real.log ((F.x i)^2)

theorem gramL : inFrame F.U (X * Xᴴ) = realDiag (fun i => (F.x i)^2) := by
  rw [← mixed_self,mixed_mul F.U F.V F.U,mixed_adj,F.diag,realDiag_adjoint,realDiag_mul]
  simp only [sq]

theorem gramR : inFrame F.V (Xᴴ * X) = realDiag (fun i => (F.x i)^2) := by
  rw [← mixed_self,mixed_mul F.V F.U F.V,mixed_adj,F.diag,realDiag_adjoint,realDiag_mul]
  simp only [sq]

theorem left : mixed F.U F.U (logLeft X) = realDiag F.logs :=
  frame_cfc F.gramL Real.log

theorem right : mixed F.V F.V (logRight X) = realDiag F.logs :=
  frame_cfc F.gramR Real.log

theorem mass : (∑ i, (F.x i)^2) = hsSq X := by
  rw [hsSq,← inFrame_trace F.U,F.gramL]
  simp only [realDiag,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_apply_eq,Complex.re_sum,
    Complex.ofReal_re]

theorem rootL : inFrame F.U (CFC.sqrt (X * Xᴴ)) = realDiag F.x := by
  let H := outFrame F.U (realDiag F.x)
  have hp : 0 ≤ H := by
    apply outFrame_nonneg
    rw [nonneg_iff_posSemidef,realDiag,Matrix.posSemidef_diagonal_iff]
    exact fun i => ⟨(F.pos i).le,rfl⟩
  have he : X * Xᴴ = H * H := by
    apply inFrame_inj F.U
    rw [F.gramL,inFrame_mul]
    simp only [H,in_out_frame,realDiag_mul,sq]
  rw [he,CFC.sqrt_mul_self H hp]
  exact in_out_frame _ _

end SquareFrame
end StrongAdditivity
