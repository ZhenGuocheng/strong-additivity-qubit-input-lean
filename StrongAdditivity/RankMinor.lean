import StrongAdditivity.RankForms

/-! # Coefficients of bordered three by three minors -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

variable {T I J : Type} [AddCommGroup T] [Module ℂ T]

def det3 (a b u c d v x y z : ℂ) : ℂ :=
  a * d * z - a * v * y - b * c * z + b * v * x + u * c * y - u * d * x

theorem border_equations {a b u c d v x y z : ℂ}
    (hp : det3 (a+1) b u c (d+1) v x y z = 0)
    (hm : det3 (a-1) b u c (d-1) v x y z = 0)
    (h : det3 a b u c d v x y z = 0) :
    z = 0 ∧ x * u + y * v = 0 ∧ x * (a * u + b * v) + y * (c * u + d * v) = 0 := by
  unfold det3 at *
  have hz : z = 0 := by linear_combination hp / 2 + hm / 2 - h
  subst z
  have ho : x * u + y * v = 0 := by linear_combination (hm - hp) / 2
  exact ⟨rfl, ho, by linear_combination h + (a+d) * ho⟩

variable [Fintype I] [Fintype J]

def entry (M : T →ₗ[ℂ] Matrix I J ℂ) (l : I → ℂ) (r : J → ℂ) : Form T where
  toFun z := l ⬝ᵥ (M z *ᵥ r)
  map_add' z w := by rw [map_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' c z := by simp only [map_smul, Matrix.smul_mulVec, dotProduct_smul,
    RingHom.id_apply]

theorem entry_det (M : T →ₗ[ℂ] Matrix I J ℂ) (z : T) (hM : (M z).rank ≤ 2)
    (l m n : I → ℂ) (r s t : J → ℂ) :
    det3 (entry M l r z) (entry M l s z) (entry M l t z)
         (entry M m r z) (entry M m s z) (entry M m t z)
         (entry M n r z) (entry M n s z) (entry M n t z) = 0 := by
  let P : Matrix (Fin 3) I ℂ := Matrix.of ![l,m,n]
  let Q : Matrix J (Fin 3) ℂ := (Matrix.of ![r,s,t])ᵀ
  have h : (P * (M z * Q)).det = 0 := by
    by_contra hn
    have hr := (Matrix.rank_mul_le_right P (M z * Q)).trans
      ((Matrix.rank_mul_le_left (M z) Q).trans hM)
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
    omega
  rw [Matrix.det_fin_three] at h
  exact h

structure Pivot (M : T →ₗ[ℂ] Matrix I J ℂ) where
  w : T
  l : I → ℂ
  m : I → ℂ
  r : J → ℂ
  s : J → ℂ
  lr : entry M l r w = 1
  ls : entry M l s w = 0
  mr : entry M m r w = 0
  ms : entry M m s w = 1

namespace Pivot

variable {M : T →ₗ[ℂ] Matrix I J ℂ} (P : Pivot M)

theorem transverse (hM : ∀ z, (M z).rank ≤ 2) (n : I → ℂ) (t : J → ℂ)
    (hnr : entry M n P.r P.w = 0) (hns : entry M n P.s P.w = 0)
    (hlt : entry M P.l t P.w = 0) (hmt : entry M P.m t P.w = 0) (z : T) :
    entry M n t z = 0 ∧
    entry M n P.r z * entry M P.l t z + entry M n P.s z * entry M P.m t z = 0 ∧
    entry M n P.r z * (entry M P.l P.r z * entry M P.l t z +
      entry M P.l P.s z * entry M P.m t z) +
    entry M n P.s z * (entry M P.m P.r z * entry M P.l t z +
      entry M P.m P.s z * entry M P.m t z) = 0 := by
  have h (v : T) := entry_det M v (hM v) P.l P.m n P.r P.s t
  have h₀ : entry M n t P.w = 0 := by
    simpa only [det3, P.lr, P.ls, P.mr, P.ms, hnr, hns, hlt, hmt, mul_zero, zero_mul,
      one_mul, sub_zero, add_zero] using h P.w
  have hp := h (z + P.w)
  have hm := h (z - P.w)
  simp only [map_add, map_sub, P.lr, P.ls, P.mr, P.ms, hnr, hns, hlt, hmt, h₀,
    sub_zero, add_zero] at hp hm
  exact border_equations hp hm (h z)

end Pivot
end StrongAdditivity.RankSpace
