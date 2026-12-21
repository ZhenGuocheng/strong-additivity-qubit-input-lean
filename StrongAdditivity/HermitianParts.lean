import StrongAdditivity.PathAlgebra

/-! # Reconstruction from two Hermitian elements of the path algebra -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {X Y H M N : SeqMat A} {s : DecayScale}

def seqPart (c : ℂ) (X : SeqMat A) := c • X + seqAdj (c • X)

def mergeParts (X Y : SeqMat A) := (2:ℂ)⁻¹ • (X + Complex.I • Y)

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
theorem seqPart_adj (c : ℂ) (X : SeqMat A) : seqAdj (seqPart c X) = seqPart c X := by
  funext j
  simp only [seqAdj,seqPart,Pi.add_apply,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,add_comm]

omit [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] in
theorem recover_parts (X : SeqMat A) :
    mergeParts (seqPart 1 X) (seqPart (-Complex.I) X) = X := by
  have he : seqAdj ((-Complex.I) • X) = Complex.I • seqAdj X := by
    funext j
    simp only [seqAdj,Pi.smul_apply,Matrix.conjTranspose_smul,star_neg,Complex.star_def,
      Complex.conj_I,neg_neg]
  rw [mergeParts,seqPart,seqPart,he,one_smul,smul_add Complex.I,smul_smul,smul_smul,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul,neg_smul,one_smul]
  rw [show X + seqAdj X + (X + -seqAdj X) = (2:ℂ) • X by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem merge_mul (X Y H : SeqMat A) : mergeParts X Y * H = mergeParts (X*H) (Y*H) := by
  simp only [mergeParts,smul_mul_assoc,add_mul]

omit [∀ j, DecidableEq (A j)] in
theorem merge_near (hx : s.Near X M) (hy : s.Near Y N) :
    s.Near (mergeParts X Y) (mergeParts M N) :=
  (hx.add (hy.smul Complex.I)).smul _

theorem recover_near (hx : s.Near (seqPart 1 X * H) M)
    (hy : s.Near (seqPart (-Complex.I) X * H) N) :
    s.Near (X*H) (mergeParts M N) := by
  have he := merge_near hx hy
  rwa [← merge_mul,recover_parts] at he

theorem merge_diag (U : (j : ℕ) → BasisU (A j)) (j : ℕ)
    {d e : A j → ℂ} (hd : inFrame (U j) (M j) = Matrix.diagonal d)
    (he : inFrame (U j) (N j) = Matrix.diagonal e) :
    inFrame (U j) (mergeParts M N j) =
      Matrix.diagonal (fun a => (2:ℂ)⁻¹ * (d a + Complex.I * e a)) := by
  simp only [mergeParts,Pi.smul_apply,Pi.add_apply,inFrame_smul,inFrame_add,hd,he]
  ext a b
  by_cases ha : a = b <;> simp [ha]

end StrongAdditivity
