import StrongAdditivity.SpectralCut

/-! # Rank-one trace tests in a spectral compression -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

def atom (U : BasisU A) (i : A) := outFrame U (Matrix.single i i (1 : ℂ))

theorem atom_nonneg (U : BasisU A) (i : A) : 0 ≤ atom U i := by
  have he : Matrix.single i i (1 : ℂ) = realDiag (fun j => if j = i then 1 else 0) := by
    ext j k
    by_cases h : j = i
    · subst j
      by_cases h' : k = i
      · subst k; simp [realDiag]
      · simp [realDiag, Ne.symm h']
    · simp [realDiag, Matrix.diagonal_apply, h, Ne.symm h]
  rw [atom, he]
  simpa only [cut, Finset.mem_singleton] using cut_positive U {i}

theorem atom_test (U : BasisU A) (i : A) (M : CMatrix A) :
    trPair (atom U i) M = expectation U i M := by
  rw [trPair, ← inFrame_trace U, inFrame_mul, atom, in_out_frame, Matrix.trace_single_mul,
    smul_eq_mul, one_mul]
  rfl

theorem atom_compress (U : BasisU A) (i : A) (P M : CMatrix A) :
    trPair (P * atom U i * P) M = expectation U i (P * M * P) := by
  rw [← atom_test, trPair, trPair, Matrix.mul_assoc (P * _) P M, Matrix.mul_assoc P (atom U i),
    Matrix.trace_mul_comm P (atom U i * (P * M))]
  simp only [Matrix.mul_assoc]

theorem expectation_square {V : BasisU A} {M : CMatrix A} {e : A → ℝ}
    (he : inFrame V M = realDiag e) (hp : ∀ j, 0 ≤ e j)
    (Z : CMatrix A) (i : A) :
    e i * (expectation V i Z)^2 ≤ expectation V i (Z * M * Zᴴ) := by
  have hh : expectation V i (Z * M * Zᴴ) =
      ∑ j, e j * Complex.normSq (inFrame V Z i j) := by
    rw [expectation, inFrame_mul, inFrame_mul, inFrame_adjoint, he,
      Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [realDiag, Matrix.mul_diagonal, mul_comm _ (e j : ℂ), mul_assoc,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hh]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    e j * Complex.normSq (inFrame V Z i j))
    (fun j _ => mul_nonneg (hp j) (Complex.normSq_nonneg _)) (Finset.mem_univ i))
  apply mul_le_mul_of_nonneg_left _ (hp i)
  rw [expectation, Complex.normSq_apply]
  nlinarith [sq_nonneg (inFrame V Z i i).im]

theorem on_range {V : BasisU A} {M P : CMatrix A} {e : A → ℝ}
    (he : inFrame V M = realDiag e) (h : P * M = M)
    (i : A) (hi : 0 < e i) : expectation V i P = 1 := by
  have hh := congrArg (fun Z => inFrame V Z i i) h
  simp only [inFrame_mul, he, realDiag, Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at hh
  have hs : inFrame V P i i = 1 :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hi.ne') (hh.trans (one_mul _).symm)
  simp [expectation, hs]

end StrongAdditivity
