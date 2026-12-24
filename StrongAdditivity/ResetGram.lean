import StrongAdditivity.ResetSupport

/-! # The cross terms vanish on tracing out the environment -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Reset
open scoped MatrixOrder ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {b : PureVector B} {e : PureVector E}
    {V : Matrix (B × E) A ℂ} {L : Matrix B A ℂ} {U : Matrix E A ℂ}

omit [Fintype A] [DecidableEq A] in
theorem Split.pair (h : Split V b e L U) (i k : B) (x y : A) :
    (∑ j, V (i,j) x * star (V (k,j) y)) =
      L i x * star (L k y) + (Uᴴ * U) y x * rankOneMatrix b.amp i k := by
  have hn : ∑ j, star (e.amp j) * e.amp j = 1 := ket_norm e
  have hc : ∑ j, star (U j y) * e.amp j = 0 := by
    simpa only [star_sum,star_mul,star_star,star_zero] using congrArg star (h.orth y)
  calc
    _ = (L i x * star (L k y)) * (∑ j, star (e.amp j) * e.amp j) +
        (L i x * star (b.amp k)) * (∑ j, star (U j y) * e.amp j) +
        (b.amp i * star (L k y)) * (∑ j, star (e.amp j) * U j x) +
        (∑ j, star (U j y) * U j x) * (b.amp i * star (b.amp k)) := by
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,h.entry,
        star_add,star_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hn,hc,h.orth,mul_one,mul_zero,mul_zero,add_zero,add_zero]
                rfl

omit [Fintype A] [DecidableEq A] in
theorem Split.gram (h : Split V b e L U) : Vᴴ * V = Lᴴ * L + Uᴴ * U := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.add_apply]
  have hh (i : B) :
      (∑ j, Vᴴ x (i,j) * V (i,j) y) =
        Lᴴ x i * L i y + (Uᴴ * U) x y * (star (b.amp i) * b.amp i) := by
    rw [Matrix.conjTranspose_apply]
    have ht := h.pair i i y x
    simp only [Matrix.conjTranspose_apply,mul_comm (star _) (V _ _)]
    rw [ht,rankOneMatrix_apply]
    ring
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ i, star (b.amp i) * b.amp i) = 1 from ket_norm b,mul_one]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem Split.remainder (h : Split V b e L U) :
    Vᴴ * V - Lᴴ * L = Uᴴ * U := by rw [h.gram,add_sub_cancel_left]

theorem Split.contraction (h : Split V b e L U) (hv : Vᴴ * V = 1) :
    Lᴴ * L ≤ 1 := by
  rw [← hv,h.gram]
  exact le_add_of_nonneg_right (posSemidef_conjTranspose_mul_self U).nonneg

end Reset

end StrongAdditivity
