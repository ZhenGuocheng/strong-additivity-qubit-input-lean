import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Spectral sums on a complex matrix pencil

No normality or simplicity of the spectrum is assumed in the polynomial trace formula.
-/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def spectralSum {R : Type} [AddCommMonoid R] (A : Matrix ι ι ℂ) (f : ℂ → R) :=
  (A.charpoly.roots.map f).sum

theorem roots_card (A : Matrix ι ι ℂ) : A.charpoly.roots.card = Fintype.card ι :=
  (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm.trans A.charpoly_natDegree_eq_dim

theorem det_poly (A : Matrix ι ι ℂ) (P : ℂ[X]) :
    (aeval A P).det = (A.charpoly.roots.map P.eval).prod := by
  have lin (a : ℂ) : (aeval A (X - C a)).det =
      (A.charpoly.roots.map (X - C a).eval).prod := by
    have he := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic
      A.charpoly_monic a
    rw [eval_charpoly] at he
    simp only [map_sub, aeval_X, aeval_C]
    change (A - Matrix.scalar ι a).det = _
    rw [← neg_sub (Matrix.scalar ι a), det_neg, he]
    simp only [show (X - C a).eval = (fun z => -(a - z)) by ext z; simp]
    rw [show (fun z => -(a - z)) = Neg.neg ∘ (fun z => a - z) from rfl,
      ← Multiset.map_map, Multiset.prod_map_neg, Multiset.card_map, roots_card]
  have mul (U V : ℂ[X])
      (hu : (aeval A U).det = (A.charpoly.roots.map U.eval).prod)
      (hv : (aeval A V).det = (A.charpoly.roots.map V.eval).prod) :
      (aeval A (U * V)).det = (A.charpoly.roots.map (U * V).eval).prod := by
    rw [map_mul, det_mul, hu, hv, show (U * V).eval = fun z => U.eval z * V.eval z by
      ext z; simp, Multiset.prod_map_mul]
  have aux (s : Multiset ℂ) : let Q := (s.map fun a => X - C a).prod
      (aeval A Q).det = (A.charpoly.roots.map Q.eval).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul _ _ (lin a) ih
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  apply mul _ _ _ (aux _)
  simp only [aeval_C, show (C P.leadingCoeff).eval = fun _ : ℂ => P.leadingCoeff by
    ext; simp]
  change (Matrix.diagonal (fun _ : ι => P.leadingCoeff)).det = _
  simp [roots_card]

theorem poly_spectrum (A : Matrix ι ι ℂ) (P : ℂ[X]) :
    (aeval A P).charpoly.roots = A.charpoly.roots.map P.eval := by
  have he : (aeval A P).charpoly =
      ((A.charpoly.roots.map P.eval).map fun a => X - C a).prod := by
    apply Polynomial.funext
    intro z
    rw [eval_charpoly]
    have h := det_poly A (C z - P)
    rw [map_sub, aeval_C] at h
    change (Matrix.scalar ι z - aeval A P).det = _ at h
    rw [h, eval_multiset_prod]
    simp [Multiset.map_map]
  rw [he, roots_multiset_prod_X_sub_C]

theorem trace_poly (A : Matrix ι ι ℂ) (P : ℂ[X]) :
    spectralSum A P.eval = (aeval A P).trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, poly_spectrum]
  rfl

theorem mem_spec (A : Matrix ι ι ℂ) {x : ℂ} :
    x ∈ spectrum ℂ A ↔ x ∈ A.charpoly.roots := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots A.charpoly_monic.ne_zero]

theorem spec_eval {A : Matrix ι ι ℂ} {x : ℂ} (hx : x ∈ spectrum ℂ A) (P : ℂ[X]) :
    P.eval x ∈ spectrum ℂ (aeval A P) := by
  rw [mem_spec, poly_spectrum]
  exact Multiset.mem_map.mpr ⟨x,(mem_spec A).mp hx,rfl⟩

theorem spectral_h {A : Matrix ι ι ℂ} (h : A.IsHermitian) {R : Type} [AddCommMonoid R]
    (f : ℂ → R) : spectralSum A f = ∑ i, f (h.eigenvalues i) := by
  simp [spectralSum, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]

end StrongAdditivity.Reflection
