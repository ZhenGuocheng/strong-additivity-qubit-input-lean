import StrongAdditivity.FrameOrder
import Mathlib.Topology.MetricSpace.Contracting

/-! # Positive corrections propagated along the two neighboring edges -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]

theorem outFrame_mono (U : BasisU A) {X Y : CMatrix A} (h : X ≤ Y) :
    outFrame U X ≤ outFrame U Y := conj_mono' h _

theorem outFrame_nonneg (U : BasisU A) {X : CMatrix A} (h : 0 ≤ X) :
    0 ≤ outFrame U X := ((nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same _).nonneg

@[simp] theorem norm_outFrame (U : BasisU A) (X : CMatrix A) : ‖outFrame U X‖ = ‖X‖ := by
  rw [outFrame, CStarRing.norm_mul_mem_unitary _ (show star (U : CMatrix A) ∈ unitary (CMatrix A)
    from (star U).2), CStarRing.norm_mem_unitary_mul _ U.2]

@[simp] theorem norm_inFrame (U : BasisU A) (X : CMatrix A) : ‖inFrame U X‖ = ‖X‖ := by
  rw [← norm_outFrame U (inFrame U X),out_in_frame]

theorem outFrame_sub (U : BasisU A) (X Y : CMatrix A) :
    outFrame U (X-Y) = outFrame U X - outFrame U Y := by
  simp only [outFrame,Matrix.mul_sub,Matrix.sub_mul]

def repairStep (r c : I → I) (U : I → BasisU A) (H : I → CMatrix A) (t : ℝ)
    (Z : I → CMatrix A) (i : I) :=
  H i + t • (Z (r i) + outFrame (U i) (inFrame (U (c i)) (Z (c i))))

variable (r c : I → I) (U : I → BasisU A) (H : I → CMatrix A) {t b : ℝ}

theorem repair_distance (ht : 0 ≤ t) (X Y : I → CMatrix A) :
    dist (repairStep r c U H t X) (repairStep r c U H t Y) ≤ 2*t * dist X Y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*t*‖X-Y‖)).mpr
  intro i
  rw [Pi.sub_apply,repairStep,repairStep,add_sub_add_left_eq_sub,← smul_sub,
    add_sub_add_comm,← outFrame_sub,← inFrame_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [norm_outFrame,norm_inFrame]
  have h (j) : ‖X j - Y j‖ ≤ ‖X-Y‖ := norm_le_pi_norm (X-Y) j
  nlinarith [h (r i),h (c i)]

theorem repair_fixed (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2) (hb : 0 ≤ b)
    (hh : ∀ i, 0 ≤ H i ∧ (H i).trace.re ≤ b) :
    ∃ Z : I → CMatrix A, (∀ i, 0 ≤ Z i ∧ (Z i).trace.re ≤ 2*b) ∧
      ∀ i, Z i = H i + t • (Z (r i) + outFrame (U i) (inFrame (U (c i)) (Z (c i)))) := by
  let f := repairStep r c U H t
  have hf : ContractingWith (⟨2*t,by positivity⟩ : ℝ≥0) f :=
    ⟨show 2*t < 1 by linarith, LipschitzWith.of_dist_le_mul (repair_distance r c U H ht)⟩
  let Z := ContractingWith.fixedPoint f hf
  have hl : Tendsto (fun n => f^[n] 0) atTop (𝓝 Z) := hf.tendsto_iterate_fixedPoint 0
  have h (n : ℕ) (i) : 0 ≤ f^[n] 0 i ∧ (f^[n] 0 i).trace.re ≤ 2*b := by
    induction n generalizing i with
    | zero => simp [hb]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold f repairStep
      refine ⟨add_nonneg (hh i).1 (smul_nonneg ht (add_nonneg (ih _).1
        (outFrame_nonneg _ (inFrame_nonneg _ (ih _).1)))),?_⟩
      rw [Matrix.trace_add,Complex.add_re,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,
        Matrix.trace_add,Complex.add_re,outFrame_trace,inFrame_trace]
      have hs := add_le_add (ih (r i)).2 (ih (c i)).2
      unfold f repairStep at hs
      nlinarith only [(hh i).2, mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_right ht' hb]
  refine ⟨Z, fun i => ?_, fun i => congrFun hf.fixedPoint_isFixedPt.symm i⟩
  have hm := (continuous_apply i).continuousAt.tendsto.comp hl
  have htr : Continuous (fun M : CMatrix A => M.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact ⟨ge_of_tendsto hm (Eventually.of_forall fun n => (h n i).1),
    le_of_tendsto ((htr.tendsto _).comp hm) (Eventually.of_forall fun n => (h n i).2)⟩

end StrongAdditivity
