import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Finite ensembles and affine tests

Carathéodory gives a compact parametrization of the convex hull of a compact
family. Separating a point directly from this hull avoids assuming a supporting
hyperplane at a boundary state.
-/

noncomputable section

namespace StrongAdditivity

open Set Module

/-- Finite probability vectors. The label type may be empty, in which case there
are no such vectors. -/
def Law (ι : Type) [Fintype ι] :=
  {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

namespace Law

variable {ι : Type} [Fintype ι]

def weight (w : Law ι) : ι → ℝ := w.val

instance : CoeFun (Law ι) (fun _ => ι → ℝ) := ⟨weight⟩

theorem nonneg (w : Law ι) (i : ι) : 0 ≤ w i := w.property.1 i
@[simp] theorem sum (w : Law ι) : ∑ i, w i = 1 := w.property.2

theorem le_one (w : Law ι) (i : ι) : w i ≤ 1 :=
  (Finset.single_le_sum (f := w) (fun j _ => w.nonneg j)
    (Finset.mem_univ i)).trans_eq w.sum

theorem mean_const (w : Law ι) (c : ℝ) : ∑ i, w i * c = c := by
  rw [← Finset.sum_mul, w.sum, one_mul]

theorem mean_mono (w : Law ι) {f g : ι → ℝ} (h : ∀ i, 0 < w i → f i ≤ g i) :
    ∑ i, w i * f i ≤ ∑ i, w i * g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (w.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

instance : TopologicalSpace (Law ι) := inferInstanceAs
  (TopologicalSpace {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})

instance : CompactSpace (Law ι) := by
  unfold Law
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1))
  · refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    change IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · intro w hw
    exact ⟨hw.1, fun i => le_one ⟨w, hw⟩ i⟩

theorem continuous_eval (i : ι) : Continuous fun w : Law ι => w i :=
  (continuous_apply i).comp continuous_subtype_val

end Law

section Hull

variable {E A : Type} [AddCommGroup E] [Module ℝ E]

/-- A convex combination, including ones with zero weights. -/
theorem sum_mem_hull {ι : Type} [Fintype ι] (w : Law ι) (p : A → E) (x : ι → A) :
    (∑ i, w i • p (x i)) ∈ convexHull ℝ (range p) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => w.nonneg i) w.sum
    (fun i _ => subset_convexHull ℝ _ (mem_range_self (x i)))

/-- In the converse direction the weights can all be chosen strictly positive. -/
theorem exists_sum_of_mem_hull {p : A → E} {y : E} (hy : y ∈ convexHull ℝ (range p)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : Law ι) (x : ι → A),
      (∀ i, 0 < w i) ∧ AffineIndependent ℝ (p ∘ x) ∧ ∑ i, w i • p (x i) = y := by
  obtain ⟨ι, inst, z, w, hz, ha, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  choose x hx using fun i => hz (mem_range_self i)
  refine ⟨ι, inst, ⟨w, fun i => (hw i).le, hsum⟩, x, hw, ?_, ?_⟩
  · rwa [show p ∘ x = z from funext hx]
  · change ∑ i, w i • p (x i) = y
    simpa only [hx] using heq

variable [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [TopologicalSpace A] [CompactSpace A]

/-- Compactness of all ensemble averages, with varying finite label sets. -/
theorem isCompact_hull {p : A → E} (hp : Continuous p) :
    IsCompact (convexHull ℝ (range p)) := by
  let N := finrank ℝ E + 2
  let F (n : Fin N) (u : Law (Fin n.val) × (Fin n.val → A)) :=
    ∑ i, u.1 i • p (u.2 i)
  have h : convexHull ℝ (range p) = ⋃ n : Fin N, range (F n) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι, inst, w, x, _, ha, he⟩ := exists_sum_of_mem_hull hy
      let n : Fin N := ⟨Fintype.card ι, Nat.lt_succ_of_le
        (ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))⟩
      let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
      let v : Law (Fin n.val) := ⟨w ∘ e, fun i => w.nonneg _, (e.sum_comp w).trans w.sum⟩
      refine mem_iUnion.mpr ⟨n, ⟨(v, x ∘ e), ?_⟩⟩
      exact (e.sum_comp (fun i => w i • p (x i))).trans he
    · intro hy
      obtain ⟨n, ⟨v, x⟩, rfl⟩ := mem_iUnion.mp hy
      exact sum_mem_hull v p x
  rw [h]
  refine isCompact_iUnion fun n => isCompact_range ?_
  exact continuous_finsetSum _ fun i _ =>
    ((Law.continuous_eval i).comp continuous_fst).smul
      (hp.comp ((continuous_apply i).comp continuous_snd))

end Hull

section Separation

variable {E A : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- If every affine tilt is beaten by some pure point, then at the specified
barycenter there is a finite mixture of no greater cost. No differentiability
or full-rank assumption on the barycenter is needed. -/
theorem hull_cost_le_of_tests {p : A → E} {g : A → ℝ}
    {x : E} {s : ℝ}
    (hc : IsClosed (convexHull ℝ (range fun a => (p a, g a))))
    (hx : ∃ t : ℝ, (x, t) ∈ convexHull ℝ (range fun a => (p a, g a)))
    (h : ∀ L : E →ₗ[ℝ] ℝ, ∃ a, g a + L (p a) ≤ s + L x) :
    ∃ t : ℝ, (x, t) ∈ convexHull ℝ (range fun a => (p a, g a)) ∧ t ≤ s := by
  by_contra! hn
  obtain ⟨t, ht⟩ := hx
  have hst := hn t ht
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc
      (show (x, s) ∉ _ from fun hs => lt_irrefl _ (hn s hs))
  let c := f (0, 1)
  let l := f.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  have he (y : E) (b : ℝ) : f (y, b) = l y + b * c := by
    calc
      f (y, b) = f ((y, (0 : ℝ)) + b • ((0 : E), (1 : ℝ))) := by simp
      _ = _ := by rw [map_add, map_smul]; rfl
  have hft := hf.trans (hu _ ht)
  rw [he, he, add_lt_add_iff_left] at hft
  have hpos : 0 < c := pos_of_mul_pos_right
    (show 0 < (t - s) * c by rw [sub_mul]; exact sub_pos.mpr hft) (sub_nonneg.mpr hst.le)
  obtain ⟨a, ha⟩ := h (c⁻¹ • l)
  have hfa := hf.trans (hu _ (subset_convexHull ℝ _ (mem_range_self a)))
  rw [he, he] at hfa
  simp only [LinearMap.smul_apply, smul_eq_mul] at ha
  have hh := mul_le_mul_of_nonneg_left ha hpos.le
  rw [mul_add, mul_add, mul_inv_cancel_left₀ hpos.ne', mul_inv_cancel_left₀ hpos.ne'] at hh
  linarith

end Separation

end StrongAdditivity
