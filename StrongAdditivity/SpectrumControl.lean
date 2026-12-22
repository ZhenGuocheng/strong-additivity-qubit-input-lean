import StrongAdditivity.PolynomialSpectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Controlling all roots without choosing a continuous ordering -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem spec_finite (A : Matrix ι ι ℂ) : (spectrum ℂ A).Finite := by
  classical
  exact A.charpoly.roots.toFinset.finite_toSet.subset fun _ hx =>
    Multiset.mem_toFinset.mpr ((mem_spec A).mp hx)

theorem eventually_spec {α : Type} {l : Filter α} {M : α → Matrix ι ι ℂ}
    {A : Matrix ι ι ℂ} (hM : Tendsto M l (𝓝 A)) {p : α → ℂ → Prop}
    (hp : ∀ x ∈ spectrum ℂ A, ∀ᶠ u in l ×ˢ 𝓝 x, p u.1 u.2) :
    ∀ᶠ k in l, ∀ x ∈ spectrum ℂ (M k), p k x := by
  classical
  have ht : ∀ x : spectrum ℂ A, ∃ U ∈ l, ∃ V ∈ 𝓝 x.val, ∀ k ∈ U, ∀ y ∈ V, p k y := by
    intro x
    obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp (hp x x.2)
    exact ⟨U,hU,V,hV,fun k hk y hy => h (a := (k,y)) ⟨hk,hy⟩⟩
  choose U hU V hV he using ht
  let S := ⋃ x, V x
  have hs : S ∈ 𝓝ˢ (spectrum ℂ A) := mem_nhdsSet_iff_forall.mpr fun x hx =>
    Filter.mem_of_superset (hV ⟨x,hx⟩) (Set.subset_iUnion V ⟨x,hx⟩)
  have := (spec_finite A).to_subtype
  have hu : ∀ᶠ k in l, ∀ x, k ∈ U x := eventually_all.mpr hU
  filter_upwards [hu, hM.eventually (upperHemicontinuous_spectrum ℂ _ A S hs)] with k hk h
  intro z hz
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (subset_of_mem_nhdsSet h hz)
  exact he x k (hk x) z hx

theorem spec_near {A : Matrix ι ι ℂ} {p : ℂ → Prop}
    (hp : ∀ x ∈ spectrum ℂ A, ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ B in 𝓝 A, ∀ y ∈ spectrum ℂ B, p y :=
  eventually_spec tendsto_id fun x hx => tendsto_snd.eventually (hp x hx)

theorem sum_congr {R : Type} [AddCommMonoid R] {A : Matrix ι ι ℂ} {f g : ℂ → R}
    (h : ∀ x ∈ spectrum ℂ A, f x = g x) : spectralSum A f = spectralSum A g := by
  unfold spectralSum
  rw [Multiset.map_congr rfl (fun x hx => h x ((mem_spec A).mpr hx))]

theorem sum_le {A : Matrix ι ι ℂ} {f g : ℂ → ℝ}
    (h : ∀ x ∈ spectrum ℂ A, f x ≤ g x) : spectralSum A f ≤ spectralSum A g :=
  Multiset.sum_map_le_sum_map _ _ fun x hx => h x ((mem_spec A).mpr hx)

theorem sum_re (A : Matrix ι ι ℂ) (f : ℂ → ℂ) :
    (spectralSum A f).re = spectralSum A (fun x => (f x).re) := by
  unfold spectralSum
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]

theorem sum_norm {A : Matrix ι ι ℂ} {f : ℂ → ℂ} {c : ℝ}
    (h : ∀ x ∈ spectrum ℂ A, ‖f x‖ ≤ c) :
    ‖spectralSum A f‖ ≤ Fintype.card ι * c := by
  have h' : ∀ x ∈ A.charpoly.roots, ‖f x‖ ≤ c := fun x hx => h x ((mem_spec A).mpr hx)
  revert h'
  rw [← roots_card A]
  unfold spectralSum
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    intro h'
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul,one_mul,add_comm _ c]
    exact add_le_add (h' x (by simp)) (ih fun y hy => h' y (Multiset.mem_cons_of_mem hy))

theorem sum_sub (A : Matrix ι ι ℂ) (f g : ℂ → ℂ) :
    spectralSum A f - spectralSum A g = spectralSum A (fun x => f x - g x) :=
  Multiset.sum_map_sub.symm

theorem sum_mul (A : Matrix ι ι ℂ) (c : ℂ) (f : ℂ → ℂ) :
    c * spectralSum A f = spectralSum A (fun x => c * f x) := by
  unfold spectralSum
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [mul_add,ih]

end StrongAdditivity.Reflection
