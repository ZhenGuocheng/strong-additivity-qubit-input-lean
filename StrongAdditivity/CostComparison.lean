import StrongAdditivity.CostSchemeBound
import StrongAdditivity.CostTensor
import StrongAdditivity.CostConvexity

/-! # The regularized cost of a coupling of identical marginals -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open Filter Topology
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {τ : State (C × D)} {a : ℝ}

theorem Scheme.rate (S : Scheme ρ τ a) : EC τ ≤ 2 * (EC ρ + a) := by
  apply le_of_tendsto_of_tendsto (EC_limit τ) (((EC_limit ρ).add_const a).const_mul 2)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  have hu := (S.power n).some.formation
  apply (div_le_div_of_nonneg_right hu hp.le).trans_eq
  field_simp

theorem recover {x y z : State ((A × B) × (A × B))} {p t : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (hs : (1-p)*t = p)
    (h : z.matrix = x.matrix + t • (x.matrix-y.matrix)) :
    groupPairs x = State.binaryMix p (groupPairs z) (groupPairs y) hp hq := by
  have hg : (groupPairs z).matrix = (groupPairs x).matrix +
      t • ((groupPairs x).matrix-(groupPairs y).matrix) :=
    congrArg (fun M : CMatrix ((A × B) × (A × B)) =>
      M.submatrix (Equiv.prodProdProdComm A B A B).symm
        (Equiv.prodProdProdComm A B A B).symm) h
  apply State.ext
  rw [binary_matrix,hg,smul_add,smul_smul,hs,smul_sub,← add_sub_assoc,sub_add_cancel,
    ← add_smul,sub_add_cancel,one_smul]

theorem tangent {x y z b t : ℝ} (ht : 0 < t)
    (hc : 2*x ≤ (1-t/(1+t))*z + t/(1+t)*y)
    (hu : z ≤ 2 * (x+b)) : 2*x ≤ y + 2*b/t := by
  have hp : 0 < 1+t := by positivity
  rw [show 1-t/(1+t) = 1/(1+t) by field_simp; ring,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,le_div_iff₀ hp] at hc
  rw [add_comm y,← sub_le_iff_le_add,le_div_iff₀ ht]
  linarith

/-- For two identical marginals the product minimizes the regularized cost. -/
theorem identical (ρ : State (A × B)) (ω : State ((A × B) × (A × B)))
    (hl : ω.marginalA = ρ) (hr : ω.marginalB = ρ) :
    2 * EC ρ ≤ EC (groupPairs ω) := by
  obtain ⟨c,hc,hs⟩ := scheme_exists ρ ω hl hr
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm : Tendsto (fun t : ℝ => c*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (ht.pow 2).const_mul c
  obtain ⟨t,ht₀,ht₁,ht₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    ((radius_limit (Fintype.card A) hc).eventually (gt_mem_nhds hε)))).exists
  have ht' : 0 < t := ht₀
  obtain ⟨σ,hσ,⟨S⟩⟩ := hs t ht₁
  have hp : 0 ≤ t/(1+t) := by positivity
  have hq : t/(1+t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := convex (groupPairs σ) (groupPairs ω) hp hq
  have ha : (1-t/(1+t))*t = t/(1+t) := by field_simp; ring
  rw [← recover hp hq ha hσ,show groupPairs (ρ.prod ρ) = pairProd ρ ρ from rfl,twice] at h
  exact (tangent ht' h S.rate).trans (add_le_add le_rfl ht₂.le)

end MarginalCost

end StrongAdditivity
