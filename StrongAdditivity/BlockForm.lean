import StrongAdditivity.HilbertSchmidt
import StrongAdditivity.Objective

/-! # Orthogonal coefficient maps and their weighted inner products -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [Fintype B] [Fintype E] [Fintype D] [Fintype F]

def OrthogonalMap [DecidableEq I] (K : I → Matrix B E ℂ) (q : I → ℝ) :=
  ∀ i j, hsInner (K i) (K j) = if i = j then (q i : ℂ) else 0

omit [Fintype B] [Fintype E] [Fintype D] [Fintype F] in
theorem combine_tensor (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) :
    combine K Y = ∑ i, K i ⊗ₖ Y i := rfl

omit [Fintype B] [Fintype E] [Fintype D] [Fintype F] in
theorem combine_add (K : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) :
    combine K (Y + Z) = combine K Y + combine K Z := by
  simp only [combine_tensor, Pi.add_apply, Matrix.kronecker_add, Finset.sum_add_distrib]

omit [Fintype B] [Fintype E] [Fintype D] [Fintype F] in
theorem combine_sub (K : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) :
    combine K (Y - Z) = combine K Y - combine K Z :=
  eq_sub_of_add_eq ((combine_add K (Y-Z) Z).symm.trans (by rw [sub_add_cancel]))

omit [Fintype B] [Fintype E] [Fintype D] [Fintype F] in
theorem combine_smul (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) (r : ℝ) :
    combine K (r • Y) = r • combine K Y := by
  simp only [combine_tensor, Pi.smul_apply, Matrix.kronecker_smul, Finset.smul_sum]

omit [Fintype B] [Fintype E] [Fintype D] [Fintype F] in
theorem combine_zero (K : I → Matrix B E ℂ) :
    combine K (0 : I → Matrix D F ℂ) = 0 := by simp [combine_tensor]

theorem hsInner_tensor (K L : Matrix B E ℂ) (Y Z : Matrix D F ℂ) :
    hsInner (K ⊗ₖ Y) (L ⊗ₖ Z) = hsInner K L * hsInner Y Z := by
  simp only [hsInner, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

theorem hsInner_combine (K : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) :
    hsInner (combine K Y) (combine K Z) =
      ∑ i, ∑ j, hsInner (K i) (K j) * hsInner (Y i) (Z j) := by
  rw [hsInner, combine_tensor, combine_tensor, Matrix.conjTranspose_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ => hsInner_tensor _ _ _ _

theorem OrthogonalMap.ip_combine [DecidableEq I] {K : I → Matrix B E ℂ} {q : I → ℝ}
    (h : OrthogonalMap K q) (Y Z : I → Matrix D F ℂ) :
    ip (combine K Y) (combine K Z) = ∑ i, q i * ip (Y i) (Z i) := by
  unfold OrthogonalMap at h
  simp only [ip, hsInner_combine, h, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.re_ofReal_mul]

omit [Fintype I] in
theorem OrthogonalMap.weight [DecidableEq I] {K : I → Matrix B E ℂ} {q : I → ℝ}
    (h : OrthogonalMap K q) (i : I) : hsSq (K i) = q i := by
  rw [← HS_sq, ← ip_self, ip, h i i, ite_eq_left rfl, Complex.ofReal_re]

theorem tupleMass_eq (Y : I → Matrix D F ℂ) : tupleMass Y = ∑ i, HS (Y i) ^ 2 := by
  simp only [tupleMass, ← ip_self, ip]

theorem OrthogonalMap.HS_sq_combine [DecidableEq I] {K : I → Matrix B E ℂ} {q : I → ℝ}
    (h : OrthogonalMap K q) (Y : I → Matrix D F ℂ) :
    HS (combine K Y) ^ 2 = ∑ i, q i * HS (Y i) ^ 2 := by
  simp only [← ip_self, h.ip_combine]

theorem columns_orthogonal [DecidableEq I] [DecidableEq B] [DecidableEq E]
    (V : ReferenceIsometry I (B × E)) :
    OrthogonalMap (columns V) (fun _ => 1) := by
  intro i j
  simp [columns_orthonormal, Matrix.one_apply]

end StrongAdditivity
