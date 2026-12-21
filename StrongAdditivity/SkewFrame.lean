import StrongAdditivity.LocalClassification
import StrongAdditivity.SixArray

/-! # Normalized edge coordinates for a scaled alternating matrix -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

theorem skew_zero {H : CMatrix Tri} (h : Hᵀ = -H) (i : Tri) : H i i = 0 := by
  have he : H i i = -H i i := congrArg (fun X : CMatrix Tri => X i i) h
  linear_combination he / 2

theorem skew_orientation {H : CMatrix Tri} (h : Hᵀ = -H) (s : Slot) :
    H (position s).1 (position s).2 = orientation s.2 * H (s.1 + 1) (s.1 + 2) := by
  rcases s with ⟨e,b⟩
  cases b
  · have he : H (e+2) (e+1) = -H (e+1) (e+2) :=
      congrArg (fun X : CMatrix Tri => X (e+1) (e+2)) h
    simpa [position, orientation] using he
  · simp [position, orientation]

theorem skew_coordinates (d : Tri → ℝ) (hd : ∀ i, 0 < d i) (H : CMatrix Tri)
    (hH : Hᵀ = -H) :
    ∃ v : Tri → ℂ,
      coeff ((EdgeWeights.scaled d hd).frame.matrix *ᵥ v) = realDiag d * H := by
  let t := fun e : Tri => √(d (e+1) ^ 2 + d (e+2) ^ 2)
  let v := fun e : Tri => (t e : ℂ) * H (e+1) (e+2)
  let a := EdgeWeights.scaled d hd
  refine ⟨v, ?_⟩
  change coeff ((sixIso.matrix * a.splitIso.matrix) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec]
  change sixArray (a.splitIso.matrix *ᵥ v) = _
  apply Matrix.ext
  apply six_induction
  · intro i
    rw [six_off, realDiag, Matrix.diagonal_mul, skew_zero hH, mul_zero]
  · intro s
    have ht : 0 < t s.1 := Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos (hd _)) (sq_pos_of_pos (hd _)))
    have hs : (a.splitIso.matrix *ᵥ v) s = a.factor s * v s.1 := by
      simp [EdgeWeights.splitIso, Matrix.mulVec, dotProduct, ite_mul]
    rw [six_on, hs, realDiag, Matrix.diagonal_mul, skew_orientation hH]
    change orientation s.2 * ((d (position s).1 / t s.1 : ℝ) : ℂ) *
      ((t s.1 : ℂ) * H (s.1+1) (s.1+2)) = _
    rw [Complex.ofReal_div]
    have hn := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp

end StrongAdditivity
