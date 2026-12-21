import StrongAdditivity.BlockForm

/-! # Unit flags with a private coordinate for each summand -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E : Type} [DecidableEq I] [Fintype I] [Fintype B] [Fintype E]
    {K : I → Matrix B E ℂ} {a : ℝ}

def flagVector (a : ℝ) (i : I) : Option I → ℂ
  | none => √(1-a)
  | some j => if i = j then (√a : ℂ) else 0

def flagProj (a : ℝ) (i : I) : CMatrix (Option I) := rankOneMatrix (flagVector a i)

def flagged (a : ℝ) (K : I → Matrix B E ℂ) (i : I) := flagProj a i ⊗ₖ K i

theorem flag_norm (ha : 0 ≤ a) (ha' : a ≤ 1) (i : I) :
    (flagProj a i).trace = 1 := by
  simp [flagProj, rankOneMatrix_trace, dotProduct,Fintype.sum_option,flagVector,
    ite_mul,← sq]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow, Real.sq_sqrt ha,Real.sq_sqrt (sub_nonneg.mpr ha')]
  simp

theorem flag_square (ha : 0 ≤ a) (ha' : a ≤ 1) (i : I) :
    flagProj a i * flagProj a i = flagProj a i := by
  have ht := flag_norm ha ha' i
  rw [flagProj,rankOneMatrix_trace,dotProduct] at ht
  ext x y
  rw [Matrix.mul_apply]
  simp only [flagProj,rankOneMatrix_apply]
  calc
    _ = flagVector a i x * (∑ j, flagVector a i j * star (flagVector a i j)) *
        star (flagVector a i y) := by
          rw [Finset.mul_sum,Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [ht,mul_one]

omit [Fintype I] in
theorem flag_self (a : ℝ) (i : I) : (flagProj a i)ᴴ = flagProj a i :=
  rankOneMatrix_conjTranspose _

theorem OrthogonalMap.flag (hk : OrthogonalMap K (fun _ => 1)) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    OrthogonalMap (flagged a K) (fun _ => 1) := by
  intro i j
  rw [flagged,flagged,hsInner_tensor,hk i j]
  split
  · subst j
    rw [hsInner,flag_self,flag_square ha ha',flag_norm ha ha',one_mul]
  · rw [mul_zero]

end StrongAdditivity
