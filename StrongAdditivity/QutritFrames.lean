import StrongAdditivity.Phases

/-! # The two orthonormal frames in the qutrit examples -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

/-- Real inverse square root, regarded as a complex amplitude. -/
def invRoot (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)⁻¹

@[simp] theorem star_invRoot (n : ℕ) : star (invRoot n) = invRoot n := by
  simp [invRoot]

@[simp] theorem conj_invRoot (n : ℕ) : starRingEnd ℂ (invRoot n) = invRoot n := star_invRoot n

theorem invRoot_sq (n : ℕ) : invRoot n ^ 2 = (n : ℂ)⁻¹ := by
  rw [invRoot,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

theorem invRoot_ne {n : ℕ} (hn : 0 < n) : invRoot n ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne')

namespace Qutrit

/-- The identity and the strictly upper triangular matrix, normalized. -/
def firstBasis : Fin 2 → CMatrix Tri :=
  ![!![invRoot 3,0,0; 0,invRoot 3,0; 0,0,invRoot 3],
    !![0,invRoot 3,invRoot 3; 0,0,invRoot 3; 0,0,0]]

/-- In the order 12, 13, 23 of the manuscript. -/
def secondBasis : Tri → CMatrix Tri :=
  ![!![0,invRoot 5,0; -2*invRoot 5,0,0; 0,0,0],
    !![0,0,invRoot 10; 0,0,0; -3*invRoot 10,0,0],
    !![0,0,0; 0,0,2*invRoot 13; 0,-3*invRoot 13,0]]

set_option maxHeartbeats 800000 in
theorem first_orthogonal (i j : Fin 2) :
    hsInner (firstBasis i) (firstBasis j) = (1 : CMatrix (Fin 2)) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [firstBasis,hsInner_apply,Tri,Fin.sum_univ_succ,Matrix.one_apply] <;>
    ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 1200000 in
theorem second_orthogonal (i j : Tri) :
    hsInner (secondBasis i) (secondBasis j) = (1 : CMatrix Tri) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [secondBasis,hsInner_apply,Tri,Fin.sum_univ_succ,Matrix.one_apply,star_mul',map_ofNat] <;>
    ring_nf <;> norm_num [invRoot_sq]

def first : ReferenceIsometry (Fin 2) (Tri × Tri) := isometryOfFrame firstBasis first_orthogonal

def second : ReferenceIsometry Tri (Tri × Tri) := isometryOfFrame secondBasis second_orthogonal

theorem first_columns (i : Fin 2) : columns first i = firstBasis i := rfl
theorem second_columns (i : Tri) : columns second i = secondBasis i := rfl

def scales : Tri → ℝ := ![1,2,3]

theorem scales_pos (i : Tri) : 0 < scales i := by fin_cases i <;> norm_num [scales]

end Qutrit
end StrongAdditivity
