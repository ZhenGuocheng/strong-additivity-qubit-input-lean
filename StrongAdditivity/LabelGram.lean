import StrongAdditivity.LogLabels
import StrongAdditivity.KernelFill
import StrongAdditivity.LabelLifts
import StrongAdditivity.BlockCostLine

/-! # The coefficient Gram matrix and its support on repeated labels -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}

def total (K : I → Matrix B E ℂ) : CMatrix B := ∑ i, K i * (K i)ᴴ

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] in
theorem total_nonneg (K : I → Matrix B E ℂ) : 0 ≤ total K :=
  Finset.sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] in
theorem total_le (K : I → Matrix B E ℂ) (i : I) : K i * (K i)ᴴ ≤ total K :=
  Finset.single_le_sum (f := fun j => K j * (K j)ᴴ)
    (fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg) (Finset.mem_univ i)

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] in
theorem total_trace (h : ∀ i, hsSq (K i) ≤ 1) :
    (total K).trace.re ≤ Fintype.card I := by
  rw [total,Matrix.trace_sum,Complex.re_sum]
  simpa only [hsSq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

omit [DecidableEq I] [DecidableEq E] in
theorem respects_total (h : Respects K N M) :
    labelOp M * (total K ⊗ₖ (1:CMatrix A)) = ∑ i, (K i * (K i)ᴴ) ⊗ₖ N i := by
  have he : total K ⊗ₖ (1:CMatrix A) =
      ∑ i, (K i * (K i)ᴴ) ⊗ₖ (1:CMatrix A) := by
    ext x y
    simp [total,Matrix.sum_apply,Finset.sum_mul]
  rw [he,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply label_tensor
  intro b e hb
  by_contra hx
  have hz (j) : K i b j = 0 := by
    by_contra he
    exact hx (h i b j he)
  exact hb (by simp [Matrix.mul_apply,hz])

omit [DecidableEq I] [DecidableEq E] in
theorem respects_commute (h : Respects K N M) (hn : ∀ i, (N i).PosDef)
    (hm : ∀ b, (M b).PosDef) :
    Commute (total K ⊗ₖ (1:CMatrix A)) (labelOp M) := by
  have ht := (nonneg_iff_posSemidef.mp (total_nonneg K)).kronecker
    (nonneg_iff_posSemidef.mp (zero_le_one : (0:CMatrix A) ≤ 1))
  have hh : (∑ i, (K i * (K i)ᴴ) ⊗ₖ N i).PosSemidef :=
    nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ =>
      ((posSemidef_self_mul_conjTranspose _).kronecker (hn i).posSemidef).nonneg)
  rw [← respects_total h] at hh
  have he := hh.isHermitian.eq
  rw [conjTranspose_mul,ht.isHermitian.eq,(labels_definite hm).isHermitian.eq] at he
  exact he

omit [DecidableEq I] [DecidableEq E] in
theorem patch_kills (K : I → Matrix B E ℂ) (Z : I → CMatrix A) :
    (patch (total K) ⊗ₖ (1:CMatrix A)) * combine K Z = 0 := by
  rw [combine_tensor,Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have he := annihilate (patch_eq (nonneg_iff_posSemidef.mp (total_nonneg K))).2 (total_le K i)
  rw [← Matrix.mul_kronecker_mul,he,zero_kronecker]

end StrongAdditivity.RelativeLog
