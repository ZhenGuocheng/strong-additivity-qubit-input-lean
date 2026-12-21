import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Covering a finite positive spectrum on both sides of a shift -/

noncomputable section
namespace StrongAdditivity

def bandEdge (p z : ℝ) (j : ℕ × Bool) : ℝ :=
  if j.2 then z / p^j.1 else p^j.1 * z

variable {p q z : ℝ}

theorem bandEdge_cover (hp : 0 < p) (hp' : p < 1) (hz : 0 < z) {x : ℝ} (hx : 0 < x) :
    ∃ j : ℕ × Bool, bandEdge p z j ≤ x ∧ p*x ≤ bandEdge p z j := by
  rcases le_total z x with h|h
  · obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hz hx)
      ((div_le_one hx).mpr h) hp hp'
    refine ⟨(n,true), ?_⟩
    simp only [bandEdge, ↓reduceIte]
    rw [pow_succ'] at hl
    rw [div_le_iff₀ hx] at hu
    rw [lt_div_iff₀ hx] at hl
    rw [div_le_iff₀ (pow_pos hp _), le_div_iff₀ (pow_pos hp _)]
    constructor
    · simpa only [mul_comm] using hu
    · exact (by ring : p*x*p^n = p*p^n*x).trans_le hl.le
  · obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hx hz)
      ((div_le_one hz).mpr h) hp hp'
    refine ⟨(n+1,false), ?_⟩
    simp only [bandEdge, Bool.false_eq_true, ↓reduceIte]
    rw [div_le_iff₀ hz] at hu
    rw [lt_div_iff₀ hz] at hl
    refine ⟨hl.le,?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hp.le

theorem band_cover {A : Type} [Fintype A] (d : A → ℝ) (hd : ∀ i, 0 < d i)
    (hp : 0 < p) (hp' : p < 1) (hz : 0 < z) :
    ∃ N : ℕ, ∀ i, ∃ j ∈ (Finset.range N) ×ˢ (Finset.univ : Finset Bool),
      bandEdge p z j ≤ d i ∧ p * d i ≤ bandEdge p z j := by
  choose j hj using fun i => bandEdge_cover hp hp' hz (hd i)
  refine ⟨Finset.univ.sup (fun i => (j i).1) + 1, fun i => ⟨j i,?_,hj i⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun i => (j i).1) (Finset.mem_univ i))), Finset.mem_univ _⟩

theorem geom_bound (hp : 0 ≤ p) (hp' : p < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, p^i ≤ (1-p)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hp hp']
  exact Summable.sum_le_tsum _ (fun _ _ => pow_nonneg hp _)
    (summable_geometric_of_lt_one hp hp')

theorem band_series (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < 1) (N : ℕ) :
    (∑ j ∈ (Finset.range N) ×ˢ (Finset.univ : Finset Bool),
      if j.2 then p^j.1 else q^j.1) ≤ (1-p)⁻¹ + (1-q)⁻¹ := by
  simp only [Finset.sum_product, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    Finset.sum_add_distrib]
  exact add_le_add (geom_bound hp hp' N) (geom_bound hq hq' N)

end StrongAdditivity
