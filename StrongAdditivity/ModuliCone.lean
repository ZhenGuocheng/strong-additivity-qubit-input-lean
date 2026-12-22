import StrongAdditivity.GainCone
import StrongAdditivity.ScalarScaling

/-! # Extremal phases at fixed moduli without a trace constraint -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

theorem sixArray_unit (x : PureVector Slot) : hsSq (sixArray x.amp) = 1 := by
  rw [sixArray_energy,← mass_normSq,mass,x.trace_rankOne_eq_one,Complex.one_re]

theorem sixArray_G (x : PureVector Slot) :
    G (sixArray x.amp) = -signal sixIso.outputChannel x := by
  rw [signal_eq_ent]
  exact G_unit (liftKet sixIso x)

theorem signed_max_array (v : Slot → ℂ) :
    G (sixArray v) ≤ G (signedArray fun i => Complex.normSq (v i)) := by
  let x := normalized v
  have he : (fun i => Complex.normSq (v i)) = mass v • (diagProb x.state).weight := by
    funext i
    have h := congrArg (fun w : Slot → ℂ => Complex.normSq (w i)) (sqrt_smul_normalized v)
    change Complex.normSq (((Real.sqrt (mass v) : ℂ) • x.amp) i) = _ at h
    rw [Pi.smul_apply,smul_eq_mul,map_mul,Complex.normSq_ofReal,← sq,Real.sq_sqrt (mass_nonneg v)] at h
    change _ = mass v * diagProb x.state i
    rw [diag_ket,h]
  have hu : sixArray v = (Real.sqrt (mass v) : ℂ) • sixArray x.amp := by
    rw [← sixArray_smul,sqrt_smul_normalized]
  rw [he,hu,signed_scale (mass_nonneg v),signedArray_ket,scaled_G (mass_nonneg v),
    scaled_G (mass_nonneg v),sixArray_unit,sixArray_unit,sixArray_G,sixArray_G]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_le_neg (signed_phase_minimum x))
    (mass_nonneg v))

/-- Property (1) of the six-block proof, including zero entries and arbitrary scale. -/
theorem signed_max_moduli {p : Slot → ℝ} (hp : 0 ≤ p) {L : Matrix Tri Tri ℝ}
    (hl : ColumnSigns L p) (Z : CMatrix Tri) (hm : ∀ i j, ‖Z i j‖ = |L i j|) :
    G Z ≤ G (complexify L) := by
  let v := fun s => Z (position s).1 (position s).2
  have hv : sixArray v = Z := by
    apply Matrix.ext
    apply six_induction
    · intro i
      rw [six_off,eq_comm,← norm_eq_zero,hm,hl.diagonal,abs_zero]
    · intro s
      exact six_on v s
  have he : (fun i => Complex.normSq (v i)) = p := by
    funext i
    rw [Complex.normSq_eq_norm_sq,show ‖v i‖ = _ from hm _ _,hl.modulus,Real.sq_sqrt (hp i)]
  have h := signed_max_array v
  rw [he,hv] at h
  rw [hl.G_eq]
  exact h

end StrongAdditivity
