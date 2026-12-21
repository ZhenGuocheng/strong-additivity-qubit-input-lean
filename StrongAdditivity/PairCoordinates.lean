import StrongAdditivity.Polar
import StrongAdditivity.MixedFrame
import StrongAdditivity.HSProduct

/-! # Using independent orthonormal bases for rows and columns -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev mixed (U V : BasisU A) (X : CMatrix A) :=
  between U V X

def unmixed (U V : BasisU A) (X : CMatrix A) :=
  (U : CMatrix A) * X * star (V : CMatrix A)

variable (U V W : BasisU A) (X Y : CMatrix A)

theorem mixed_self : mixed U U X = inFrame U X := rfl

@[simp] theorem mixed_unmixed : mixed U V (unmixed U V X) = X := by
  simp only [mixed,between,unmixed,← Matrix.mul_assoc,U.2.1,one_mul]
  rw [Matrix.mul_assoc,V.2.1,mul_one]

@[simp] theorem unmixed_mixed : unmixed U V (mixed U V X) = X := by
  simp only [mixed,between,unmixed,← Matrix.mul_assoc,U.2.2,one_mul]
  rw [Matrix.mul_assoc,V.2.2,mul_one]

theorem mixed_inj : Function.Injective (mixed U V) :=
  Function.LeftInverse.injective (unmixed_mixed U V)

theorem mixed_mul : mixed U W (X*Y) = mixed U V X * mixed V W Y :=
  between_mul U V W X Y

@[simp] theorem mixed_sub : mixed U V (X-Y) = mixed U V X - mixed U V Y :=
  between_sub U V X Y

@[simp] theorem mixed_add : mixed U V (X+Y) = mixed U V X + mixed U V Y := by
  simp only [mixed,between,Matrix.mul_add,Matrix.add_mul]

theorem mixed_adj : mixed V U Xᴴ = (mixed U V X)ᴴ :=
  between_adj U V X

@[simp] theorem mixed_norm : ‖mixed U V X‖ = ‖X‖ := by
  rw [mixed,between,CStarRing.norm_mul_mem_unitary _ V.2,
    CStarRing.norm_mem_unitary_mul _ (show star (U : CMatrix A) ∈ unitary (CMatrix A)
      from (star U).2)]

@[simp] theorem unmixed_norm : ‖unmixed U V X‖ = ‖X‖ := by
  rw [← mixed_norm U V (unmixed U V X),mixed_unmixed]

@[simp] theorem mixed_sq : hsSq (mixed U V X) = hsSq X := by
  rw [hsSq,← mixed_adj,← mixed_mul,mixed_self,inFrame_trace]
  rfl

@[simp] theorem mixed_hs : HS (mixed U V X) = HS X := by
  rw [HS_sqrt,mixed_sq,HS_sqrt]

@[simp] theorem unmixed_hs : HS (unmixed U V X) = HS X := by
  rw [← mixed_hs U V (unmixed U V X),mixed_unmixed]

end StrongAdditivity
