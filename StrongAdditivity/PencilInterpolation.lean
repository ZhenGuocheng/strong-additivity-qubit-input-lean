import StrongAdditivity.PolynomialSpectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Local interpolation with the full algebraic multiplicities -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem analytic_factor {U : Set ℂ} (hu : IsOpen U) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, x ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ P : ℂ[X], ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z,
      f z = P.eval z + (s.map fun a => z - a).prod * g z := by
  induction s using Multiset.induction_on generalizing f with
  | empty => exact ⟨0,f,hf,fun z => by simp⟩
  | cons a s ih =>
    have h := (Complex.differentiableOn_dslope (hu.mem_nhds (hs a (by simp)))).mpr hf
    obtain ⟨P,g,hg,he⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) h
    refine ⟨C (f a) + (X - C a) * P,g,hg,fun z => ?_⟩
    have h' := sub_smul_dslope f a z
    rw [smul_eq_mul,he z] at h'
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X,Multiset.map_cons,Multiset.prod_cons]
    linear_combination -h'

theorem analytic_remainder (A : Matrix ι ι ℂ) {U : Set ℂ} (hu : IsOpen U)
    (hs : spectrum ℂ A ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ P : ℂ[X], ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z,
      f z = P.eval z + A.charpoly.eval z * g z := by
  obtain ⟨P,g,hg,he⟩ := analytic_factor hu A.charpoly.roots
    (fun x hx => hs ((mem_spec A).mpr hx)) hf
  refine ⟨P,g,hg,fun z => ?_⟩
  rw [(IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic]
  exact he z

theorem diff_poly {M : ℂ → Matrix ι ι ℂ} {x : ℂ}
    (h : DifferentiableAt ℂ M x) (P : ℂ[X]) :
    DifferentiableAt ℂ (fun z => aeval (M z) P) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact differentiableAt_const _ |>.mul (h.pow n)

theorem diff_trace {M : ℂ → Matrix ι ι ℂ} {x : ℂ}
    (h : DifferentiableAt ℂ M x) (P : ℂ[X]) :
    DifferentiableAt ℂ (fun z => spectralSum (M z) P.eval) x := by
  simp only [trace_poly]
  exact (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.differentiableAt.comp x
    (diff_poly h P)

end StrongAdditivity.Reflection
