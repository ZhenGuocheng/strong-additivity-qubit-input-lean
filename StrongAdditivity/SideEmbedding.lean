import StrongAdditivity.ScalarDominates
import StrongAdditivity.Padding

/-! # Isometric embeddings of the two rows and columns -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def extend (L : ReferenceIsometry A C) := ((reflIso Bit).prod L).matrix

omit [DecidableEq B] [Fintype B] in
theorem strip_extend (L : ReferenceIsometry A C) (X : Matrix (Bit × A) B ℂ) (i : Bit) :
    strip (extend L * X) i = L.matrix * strip X i := by
  change strip ((1 : CMatrix Bit).kronecker L.matrix * X) i = _
  ext a b
  simp [strip,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]

omit [DecidableEq B] [Fintype B] in
theorem cell_extend (L : ReferenceIsometry A C) (X : Matrix (Bit × A) (Bit × B) ℂ) (p : Cell) :
    cell (extend L * X) p = L.matrix * cell X p := by
  ext a b
  exact congrArg (fun M => M a (p.2,b)) (strip_extend L X p.1)

omit [DecidableEq A] [Fintype A] in
theorem cell_extend_right (R : ReferenceIsometry B D) (X : Matrix (Bit × A) (Bit × B) ℂ) (p : Cell) :
    cell (X * (extend R)ᴴ) p = cell X p * R.matrixᴴ := by
  change cell (X * ((1 : CMatrix Bit).kronecker R.matrix)ᴴ) p = _
  rw [show ((1 : CMatrix Bit).kronecker R.matrix)ᴴ =
    (1 : CMatrix Bit)ᴴ.kronecker R.matrixᴴ from Matrix.conjTranspose_kronecker _ _,
    Matrix.conjTranspose_one]
  ext a b
  simp [cell,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem sq_iso (X : Matrix A B ℂ) (L : ReferenceIsometry A C) (R : ReferenceIsometry B D) :
    hsSq (L.matrix * X * R.matrixᴴ) = hsSq X := by
  rw [hsSq,hsSq,Matrix.trace_mul_comm,Matrix.trace_mul_comm X]
  exact congrArg Complex.re (hsInner_isometries X X L R)

theorem extended_gram (X : Matrix A B ℂ) (L : ReferenceIsometry A C) (R : ReferenceIsometry B D) :
    (L.matrix * X * R.matrixᴴ) * (L.matrix * X * R.matrixᴴ)ᴴ =
    L.matrix * (X * Xᴴ) * L.matrixᴴ := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc R.matrixᴴ,R.isometry,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem g_iso {V : CMatrix A} (hv : V.PosSemidef) (L : ReferenceIsometry A C) :
    g (L.matrix * V * L.matrixᴴ) = g V := by
  let Y := CFC.sqrt V
  have he : Y * Yᴴ = V := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hv.nonneg
  have h := G_left Y _ L.isometry
  rw [Matrix.mul_assoc]
  rwa [G,G,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y,he] at h

theorem diagMass_iso {V : Side A} (hv : V.PosSemidef) (L : ReferenceIsometry A C) :
    diagMass (extend L * V * (extend L)ᴴ) = diagMass V := by
  let Y := CFC.sqrt V
  have he : Y * Yᴴ = V := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hv.nonneg
  have hf : extend L * V * (extend L)ᴴ = extend L * Y * (extend L * Y)ᴴ := by
    rw [conjTranspose_mul,Matrix.mul_assoc (extend L) Y,← Matrix.mul_assoc Y,he,Matrix.mul_assoc]
  funext i
  rw [hf,diagMass_gram,strip_extend,← he,diagMass_gram]
  simpa [reflIso] using sq_iso (strip Y i) L (reflIso (Bit × A))

end StrongAdditivity.Binary
