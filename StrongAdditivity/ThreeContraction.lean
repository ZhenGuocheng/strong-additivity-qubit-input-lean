import StrongAdditivity.WeightAmplitudes
import StrongAdditivity.ProjectionMass
import StrongAdditivity.EdgeSplit

/-! # The exact contraction identity for the symmetric three-qubit projection -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

theorem mate_preimage (x : PureVector (Q × E)) (hx : x.amp ∈ supp ζ.state.marginalA) :
    ∃ v : PureVector (Q × Q), v.amp ∈ supp ζ.state.marginalB ∧ schmidtMate V W v.amp = x.amp := by
  rw [marginal_BE] at hx
  rw [marginal_DF]
  have hv : (rankOneMatrix (schmidtMate W V x.amp)).trace = 1 := by
    rw [rankOneMatrix_trace,dotProduct_comm]
    change star (schmidtMate W V x.amp) ⬝ᵥ schmidtMate W V x.amp = 1
    rw [schmidtMate_inner W V hx hx,ket_norm,star_one]
  exact ⟨⟨_,hv⟩,schmidtMate_inverse W V hx⟩

theorem mate_entry (v : PureVector (Q × Q)) (b : Q) (e : E) :
    schmidtMate V W v.amp (b,e) =
      (Real.sqrt 3 : ℂ) * ∑ p : Q × Q, (amp3 e b p.1 p.2 / 2) * star (v.amp p) := by
  change (Real.sqrt (Fintype.card Tri : ℝ) : ℂ) *
    (∑ p : Q × Q, ζ.amp ((b,e),p) * star (v.amp p)) = _
  norm_num [Tri,ζ_amp, Fintype.sum_prod_type]

theorem partial_inner (b : PureVector Q) (v : PureVector (Q × Q)) :
    (coeff (schmidtMate V W v.amp))ᴴ *ᵥ b.amp =
      ((Real.sqrt 3 : ℂ)/2) • (U.matrixᴴ *ᵥ (b.prod v).amp) := by
  funext e
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
    coeff,Matrix.of_apply,mate_entry,star_mul',star_sum,starRingEnd_self_apply,
    Fintype.sum_prod_type,PureVector.prod_amp,U_entry,Complex.star_def,Complex.conj_ofReal,
    map_div₀,map_ofNat]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun f _ => ?_
  ring

theorem projection_identity (b : PureVector Q) (v : PureVector (Q × Q)) :
    mass ((coeff (schmidtMate V W v.amp))ᴴ *ᵥ b.amp) =
      3/4 * mass (U.imageProjector *ᵥ (b.prod v).amp) := by
  rw [partial_inner,mass_smul,projection_mass]
  have hn : Complex.normSq ((Real.sqrt 3 : ℂ)/2) = 3/4 := by
    rw [map_div₀,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]
    norm_num [Complex.normSq_apply]
  rw [hn]

theorem contraction_bound (x : PureVector (Q × E)) (hx : x.amp ∈ supp ζ.state.marginalA)
    (b : PureVector Q) : mass ((coeff x.amp)ᴴ *ᵥ b.amp) ≤ 3/4 := by
  obtain ⟨v,_,hv⟩ := mate_preimage x hx
  rw [← hv,projection_identity]
  have h := projection_shrinks U (b.prod v).amp
  rw [mass_ket] at h
  linarith

theorem spectrum_bound (x : PureVector (Q × E)) (hx : x.amp ∈ supp ζ.state.marginalA) (i : Q) :
    x.state.marginalA.pos.isHermitian.eigenvalues i ≤ 3/4 := by
  obtain ⟨b,hb⟩ := contraction_eigenvalue x i
  exact hb ▸ contraction_bound x hx b

end StrongAdditivity.RankThree
