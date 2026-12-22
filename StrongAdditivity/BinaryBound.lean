import StrongAdditivity.SideEmbedding

/-! # The priced binary inequality with arbitrary rectangular cells -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


theorem binary_bound {u : Price} (hu : ScalarBound u)
    (X : Matrix (Bit × A) (Bit × B) ℂ) {V : Side A} (hv : V.PosSemidef) :
    g (X * Xᴴ + V) - (localSum X + g V) ≤ u.charge (cellMass X) (diagMass V) := by
  let L := selectColumns (1 : Matrix.unitaryGroup (A ⊕ B) ℂ)
    (⟨Sum.inl, Sum.inl_injective⟩ : A ↪ A ⊕ B)
  let R := selectColumns (1 : Matrix.unitaryGroup (A ⊕ B) ℂ)
    (⟨Sum.inr, Sum.inr_injective⟩ : B ↪ A ⊕ B)
  let X' := extend L * X * (extend R)ᴴ
  let V' := extend L * V * (extend L)ᴴ
  have he : X' * X'ᴴ + V' = extend L * (X * Xᴴ + V) * (extend L)ᴴ := by
    rw [Matrix.mul_add,Matrix.add_mul]
    exact congrArg (· + V') (extended_gram X ((reflIso Bit).prod L) ((reflIso Bit).prod R))
  have h := scalar_square hu X' (hv.mul_mul_conjTranspose_same (extend L))
  have h1 : g (X' * X'ᴴ + V') = g (X * Xᴴ + V) :=
    (congrArg g he).trans (g_iso ((posSemidef_self_mul_conjTranspose X).add hv)
      ((reflIso Bit).prod L))
  have h2 : g V' = g V := g_iso hv ((reflIso Bit).prod L)
  have h3 : localSum X' = localSum X := by
    simp only [localSum,X',cell_extend_right,cell_extend,G_isometries]
  have h4 : cellMass X' = cellMass X := by
    funext p
    simp only [cellMass,X',cell_extend_right,cell_extend,sq_iso]
  rw [h1,h2,h3,h4,diagMass_iso hv L] at h
  exact h

end StrongAdditivity.Binary
