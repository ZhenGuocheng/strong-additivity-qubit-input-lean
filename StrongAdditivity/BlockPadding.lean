import StrongAdditivity.SixSigns
import StrongAdditivity.MatrixInvariance

/-! # The six-block entropy bound for independent block row and column sizes -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

section Padding

variable {A B C E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

theorem paddedMass (X : Matrix A B ℂ) (L : ReferenceIsometry A C) (R : ReferenceIsometry B E) :
    hsSq (L.matrix * X * R.matrixᴴ) = hsSq X := by
  simpa only [← HS_sq, ← ip_self, ip] using congrArg Complex.re (hsInner_isometries X X L R)

theorem paddedNorm (X : Matrix A B ℂ) (L : ReferenceIsometry A C) (R : ReferenceIsometry B E) :
    HS (L.matrix * X * R.matrixᴴ) = HS X := by
  rw [HS_sqrt, paddedMass, HS_sqrt]

theorem paddedEntropy (X : Matrix A B ℂ) (L : ReferenceIsometry A C) (R : ReferenceIsometry B E) :
    matrixEntropy (L.matrix * X * R.matrixᴴ) = matrixEntropy X := by
  rw [matrixEntropy, paddedMass, G_isometries, matrixEntropy]

end Padding

section DifferentBlockSizes

variable {D F : Tri → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

def tag (D : Tri → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :
    ReferenceIsometry (Σ i, D i) (Tri × (Σ i, D i)) :=
  ReferenceIsometry.ofInjective (fun x => (x.1, x)) (fun _ _ e => congrArg Prod.snd e)

def includePart (D : Tri → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (i : Tri) :
    ReferenceIsometry (D i) (Σ j, D j) :=
  ReferenceIsometry.ofInjective (Sigma.mk i) (fun a b h => by simpa using h)

def part (Z : Matrix (Σ i, D i) (Σ j, F j) ℂ) (i j : Tri) :=
  Z.submatrix (Sigma.mk i) (Sigma.mk j)

theorem tag_apply (i : Tri) (a b : Σ i, D i) :
    (tag D).matrix (i,a) b = if i = a.1 then (if a = b then 1 else 0) else 0 := by
  change (if (i,a) = (b.1,b) then (1 : ℂ) else 0) = _
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

theorem includePart_apply (i : Tri) (a : Σ i, D i) (b : D i) :
    (includePart D i).matrix a b = if a = ⟨i,b⟩ then 1 else 0 := rfl

theorem part_eq (Z : Matrix (Σ i, D i) (Σ j, F j) ℂ) (i j : Tri) :
    blockAt ((tag D).matrix * Z * (tag F).matrixᴴ) i j =
      (includePart D i).matrix * part Z i j * (includePart F j).matrixᴴ := by
  ext ⟨p,d⟩ ⟨q,f⟩
  change (((tag D).matrix * Z * (tag F).matrixᴴ) (i,⟨p,d⟩) (j,⟨q,f⟩)) = _
  by_cases hi : p = i
  · subst p
    by_cases hj : q = j
    · subst q
      simp [Matrix.mul_apply, tag_apply, includePart_apply, part]
    · simp [Matrix.mul_apply, tag_apply, includePart_apply, hj, Ne.symm hj]
  · simp [Matrix.mul_apply, tag_apply, includePart_apply, hi, Ne.symm hi]

/-- Lemma S3 for arbitrary row sizes and column sizes, including empty parts. -/
theorem six_blocks_dependent (Z : Matrix (Σ i, D i) (Σ j, F j) ℂ)
    (hz : ∀ i, part Z i i = 0) (hu : HS Z = 1)
    (L : Matrix Tri Tri ℝ) (hm : ∀ i j, |L i j| = HS (part Z i j))
    (hs : ∀ i k j, i ≠ k → i ≠ j → k ≠ j → L i j * L k j ≤ 0) :
    matrixEntropy (complexify L) +
      ∑ s : Slot, HS (part Z (position s).1 (position s).2) ^ 2 *
        matrixEntropy (part Z (position s).1 (position s).2) ≤ matrixEntropy Z := by
  let W := (tag D).matrix * Z * (tag F).matrixᴴ
  have hz' (i : Tri) : blockAt W i i = 0 := by
    unfold W
    rw [part_eq, hz i, Matrix.mul_zero, Matrix.zero_mul]
  have hm' (i j : Tri) : |L i j| = HS (blockAt W i j) := by
    unfold W
    rw [part_eq, paddedNorm, hm]
  have h := six_blocks W hz' ((paddedNorm Z (tag D) (tag F)).trans hu) L hm' hs
  unfold W at h
  simpa only [offBlocks, part_eq, paddedNorm, paddedEntropy] using h

end DifferentBlockSizes

end StrongAdditivity.Paper
