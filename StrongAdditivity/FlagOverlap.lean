import StrongAdditivity.FlagVector
import StrongAdditivity.Conditionals

/-! # The overlap with the common flag, independent of block size -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Kronecker
variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {a : ℝ}

def OrthogonalMap.toIso (hk : OrthogonalMap K (fun _ => 1)) :
    ReferenceIsometry I (B × E) :=
  isometryOfFrame K (fun i j => by simp only [hk i j,Matrix.one_apply,Complex.ofReal_one])

theorem OrthogonalMap.columns_iso (hk : OrthogonalMap K (fun _ => 1)) :
    columns hk.toIso = K := rfl

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] [DecidableEq D] [DecidableEq F] in
theorem hsInner_cross (K L : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) :
    hsInner (combine K Y) (combine L Z) =
      ∑ i, ∑ j, hsInner (K i) (L j) * hsInner (Y i) (Z j) := by
  rw [hsInner,combine_tensor,combine_tensor,Matrix.conjTranspose_sum,Matrix.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ => hsInner_tensor _ _ _ _

theorem flag_inner (ha : a ≤ 1) (i : I) :
    hsInner (flagProj a i) (flagProj 0 i) = ((1-a : ℝ) : ℂ) := by
  simp [hsInner_apply,flagProj,rankOneMatrix_apply,Fintype.sum_option,flagVector,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr ha)]

omit [DecidableEq B] [DecidableEq E] in
theorem OrthogonalMap.flag_cross (hk : OrthogonalMap K (fun _ => 1)) (ha : a ≤ 1)
    (i j : I) :
    hsInner (flagged a K i) (flagged 0 K j) =
      ((1-a : ℝ) : ℂ) * hsInner (K i) (K j) := by
  rw [flagged,flagged,hsInner_tensor]
  by_cases hi : i = j
  · subst j
    rw [flag_inner ha]
  · simp only [hk i j,hi,↓reduceIte,mul_zero]

omit [DecidableEq B] [DecidableEq E] [DecidableEq D] [DecidableEq F] in
theorem OrthogonalMap.flag_inner_combine (hk : OrthogonalMap K (fun _ => 1))
    (ha : a ≤ 1) (Y : I → Matrix D F ℂ) :
    hsInner (combine (flagged a K) Y) (combine (flagged 0 K) Y) =
      ((1-a : ℝ) : ℂ) * hsInner (combine K Y) (combine K Y) := by
  simp only [hsInner_cross,hk.flag_cross ha,Finset.mul_sum,mul_assoc]

end StrongAdditivity
