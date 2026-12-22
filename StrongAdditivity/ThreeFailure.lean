import StrongAdditivity.ThreeEndpoint
import StrongAdditivity.ThreeContraction
import StrongAdditivity.BellMean

/-! # The minimum on the full BE support and the failed retained-average inequality -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

theorem entropy_lower (x : PureVector (Q × E)) (hx : x.amp ∈ supp ζ.state.marginalA) :
    Real.binEntropy (1/4) ≤ ent x := by
  let ρ := x.state.marginalA
  let t := ρ.pos.isHermitian.eigenvalues
  have ht : t 0 + t 1 = 1 := by
    have h : ∑ i, t i = 1 := eigenvalue_sum ρ
    rw [Fin.sum_univ_two] at h
    exact h
  have he : ent x = -(phi (t 0) + phi (t 1)) := by
    change entropy ρ = _
    rw [← neg_neg (entropy ρ),← g_state,g_spectral ρ.pos.isHermitian]
    simp [Q,Fin.sum_univ_succ,t]
  rw [he,Qutrit.binary_phi,neg_le_neg_iff,add_comm (phi (1/4)),show (1:ℝ)-1/4 = 3/4 by norm_num]
  rcases le_total (t 1) (t 0) with h|h
  · exact Bloch.phi_pair (by norm_num) h (spectrum_bound x hx 0) (by linarith)
  · rw [add_comm (phi (t 0))]
    exact Bloch.phi_pair (by norm_num) h (spectrum_bound x hx 1) (by linarith)

theorem minimum_BE : IsLeast {s : ℝ | ∃ x : PureVector (Q × E),
    x.amp ∈ supp ζ.state.marginalA ∧ ent x = s} (Real.binEntropy (1/4)) := by
  refine ⟨⟨_,endpoint_in_support,endpoint_entropy⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact entropy_lower x hx

theorem formation_lower : Real.binEntropy (1/4) ≤ EF ζ.state.marginalA :=
  le_roof_of_support ent_continuous _ entropy_lower

theorem minimum_excess :
    Real.binEntropy (1/4) + retained (coherent (rotate W)) -
      entropy (groupPairs ζ.state).marginalA = 1/4 * Real.log (4096/2187) := by
  rw [bell_average,entropy_BD,entropy_gap]

theorem retained_fails :
    jointEnt (rotate V) (coherent (rotate W)) <
      EF ζ.state.marginalA + retained (coherent (rotate W)) := by
  rw [jointEnt,bell_decomposition,entropy_BD,bell_average]
  exact entropy_gap_pos.trans_le (add_le_add formation_lower le_rfl)

theorem minimum_fails :
    ∀ x : PureVector (Q × E), x.amp ∈ supp ζ.state.marginalA →
      jointEnt (rotate V) (coherent (rotate W)) < ent x + retained (coherent (rotate W)) := by
  intro x hx
  rw [jointEnt,bell_decomposition,entropy_BD,bell_average]
  exact entropy_gap_pos.trans_le (add_le_add (entropy_lower x hx) le_rfl)

end StrongAdditivity.RankThree
