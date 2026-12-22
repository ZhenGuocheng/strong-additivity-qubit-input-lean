import StrongAdditivity.Convex
import Mathlib.Tactic.Linarith

/-! # Positive optima of homogeneous objectives on a finite simplex -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

variable {J : Type} [Fintype J]

def total (w : J → ℝ) := ∑ j, w j
def Full (w : J → ℝ) := ∀ j, 0 < w j

structure Peak (F : (J → ℝ) → ℝ) (w : J → ℝ) : Prop where
  nn : 0 ≤ w
  norm : total w = 1
  pos : 0 < F w
  bound : ∀ u, 0 ≤ u → F u ≤ total u * F w

def Faces (F : (J → ℝ) → ℝ) : Prop :=
  ∀ u, 0 ≤ u → (∃ j, u j = 0) → F u ≤ 0

variable {F : (J → ℝ) → ℝ} {w : J → ℝ}

theorem Peak.full (h : Peak F w) (hf : Faces F) : Full w := by
  intro j
  exact lt_of_le_of_ne (h.nn j) fun he => h.pos.not_ge (hf w h.nn ⟨j,he.symm⟩)

theorem total_pos (h : 0 ≤ w) (hn : w ≠ 0) : 0 < total w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun i _ => h i) ⟨j,Finset.mem_univ _,(h j).lt_of_ne (Ne.symm hj)⟩

theorem total_lt {v : J → ℝ} (h : v ≤ w) (hne : v ≠ w) : total v < total w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun i _ => h i) ⟨j,Finset.mem_univ _,(h j).lt_of_ne hj⟩

theorem as_law (h : 0 ≤ w) (hn : w ≠ 0) :
    ∃ p : Law J, w = total w • p.weight := by
  have hp := total_pos h hn
  have he : 0 ≤ (total w)⁻¹ • w := smul_nonneg (inv_pos.mpr hp).le h
  have hs : ∑ i, ((total w)⁻¹ • w) i = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨⟨_,he,hs⟩,?_⟩
  exact (smul_inv_smul₀ hp.ne' w).symm

theorem attain {u : J → ℝ} (hc : Continuous F) (hz : F 0 = 0)
    (hom : ∀ (v : J → ℝ), 0 ≤ v → ∀ r : ℝ, 0 < r → F (r • v) = r * F v)
    (hu : 0 ≤ u) (hp : 0 < F u) : ∃ w, Peak F w := by
  have hn : u ≠ 0 := fun he => hp.ne' ((congrArg F he).trans hz)
  obtain ⟨p,he⟩ := as_law hu hn
  have hd : Continuous (fun p : Law J => F p.weight) :=
    hc.comp (continuous_pi fun j => Law.continuous_eval j)
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (mem_univ p))
    hd.continuousOn
  have hmax (v : Law J) : F v.weight ≤ F w.weight := hw (mem_univ v)
  refine ⟨w.weight,w.nonneg,w.sum,?_,?_⟩
  · have hx : F u = total u * F p.weight :=
      (congrArg F he).trans (hom _ p.nonneg _ (total_pos hu hn))
    exact (pos_of_mul_pos_right (hx ▸ hp : 0 < total u * F p.weight)
      (total_pos hu hn).le).trans_le (hmax p)
  · intro v hv
    by_cases hv' : v = 0
    · simp [hv',hz,total]
    obtain ⟨q,hq⟩ := as_law hv hv'
    have hx := (congrArg F hq).trans (hom _ q.nonneg _ (total_pos hv hv'))
    exact hx.trans_le (mul_le_mul_of_nonneg_left (hmax q) (total_pos hv hv').le)

end StrongAdditivity.Columns
