import StrongAdditivity.ShiftedEntropy

/-! # The logarithmic coefficient of a perturbation at the kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}

theorem gain_shift_upper (hx : 0 ≤ X) (ht : 0 ≤ T) (hs : 0 < s) :
    g (X + s • T) - g X ≤ s * (trPair T (cfc Real.log (X + s • (1 : CMatrix A))) +
      (Real.log (1+‖T‖) + 1) * T.trace.re) := by
  let S := X + s • (1 : CMatrix A)
  have hp : S.PosDef := shifted_pd hx hs
  have h₀ : X ≤ S := le_add_of_nonneg_right (smul_nonneg hs.le zero_le_one)
  have ht' := smul_nonneg hs.le ht
  have h₁ := g_increment hx h₀ ht'
  have h₂ := hp.add_posSemidef (nonneg_iff_posSemidef.mp ht')
  have h₃ := g_supporting h₂ hp
  have he : S - (S + s • T) = -(s • T) := by abel
  change trPair (cfc Real.log (S + s • T) + 1) _ ≤ _ at h₃
  rw [he,← neg_smul,trPair_smul,trPair_comm _ T,trPair_add] at h₃
  have hm := (CStarAlgebra.norm_le_iff_le_algebraMap T (norm_nonneg T) ht).mp le_rfl
  rw [Algebra.algebraMap_eq_smul_one] at hm
  have hu : S + s • T ≤ (1+‖T‖) • S := by
    rw [add_smul,one_smul]
    apply add_le_add le_rfl
    apply (smul_le_smul_of_nonneg_left hm hs.le).trans
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_left hx) (norm_nonneg _)
  have hl := trPair_mono ht (log_order h₂ hu)
  rw [log_scale hp (by positivity),trPair_add,trPair_smul] at hl
  have ht₁ : trPair T 1 = T.trace.re := by rw [trPair,Matrix.mul_one]
  rw [ht₁] at hl h₃
  apply h₁.trans
  change _ ≤ s * (trPair T (cfc Real.log S) + _)
  linarith only [h₃,mul_le_mul_of_nonneg_left hl hs.le]

def kerPart (X : CMatrix A) := cfc (fun x : ℝ => if x = 0 then (1:ℝ) else 0) X

theorem shift_log_limit (hx : 0 ≤ X) (T : CMatrix A) :
    Tendsto (fun s : ℝ => trPair T (cfc Real.log (X+s • (1:CMatrix A))) / Real.log s)
      (𝓝[>] 0) (𝓝 (trPair T (kerPart X))) := by
  let h := (nonneg_iff_posSemidef.mp hx).isHermitian
  let U := h.eigenvectorUnitary
  let d := h.eigenvalues
  have hd := hermitian_frame h
  have hp (i) : 0 ≤ d i := (nonneg_iff_posSemidef.mp hx).eigenvalues_nonneg i
  have hl (i) : Tendsto (fun s : ℝ => Real.log (d i+s) / Real.log s)
      (𝓝[>] 0) (𝓝 (if d i = 0 then (1:ℝ) else 0)) := by
    split
    next he =>
      simp only [he,zero_add]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ) < 1) :
        ∀ᶠ s in 𝓝 (0:ℝ), s < 1).filter_mono nhdsWithin_le_nhds] with s hs hu
      exact (div_self (Real.log_neg hs hu).ne).symm
    next he =>
      have hp' := (hp i).lt_of_ne (Ne.symm he)
      have hh : Tendsto (fun s : ℝ => Real.log (d i+s)) (𝓝[>] 0) (𝓝 (Real.log (d i))) := by
        simpa using! ((tendsto_const_nhds (x := d i)).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))).log (by simpa using hp'.ne')
      exact hh.div_atBot Real.tendsto_log_nhdsGT_zero
  have hpair (M : CMatrix A) (v : A → ℝ) (he : inFrame U M = realDiag v) :
      trPair T M = ∑ i, (inFrame U T i i).re * v i := by
    rw [trPair,← inFrame_trace U,inFrame_mul,he]
    simp [Matrix.trace,realDiag,Complex.re_sum,Matrix.mul_diagonal,Complex.mul_re]
  simp_rw [hpair _ _ (frame_cfc (shift_frame hd _) Real.log),
    kerPart,hpair _ _ (frame_cfc hd _),Finset.sum_div,mul_div_assoc]
  exact tendsto_finsetSum _ fun i _ => (hl i).const_mul _

theorem ker_coefficient (hx : 0 ≤ X) (ht : 0 ≤ T) :
    Tendsto (fun s : ℝ => (g (X+s • T)-g X)/(s*Real.log s))
      (𝓝[>] 0) (𝓝 (trPair T (kerPart X))) := by
  let f (c s : ℝ) := (trPair T (cfc Real.log (X+s • (1:CMatrix A))) + c)/Real.log s
  have hl (c) : Tendsto (f c) (𝓝[>] 0) (𝓝 (trPair T (kerPart X))) := by
    simpa only [f,add_div,add_zero] using!
      (shift_log_limit hx T).add (Real.tendsto_log_nhdsGT_zero.const_div_atBot c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl ((Real.log (1+‖T‖)+1)*T.trace.re)) (hl (T.trace.re - Fintype.card A)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_lt_atBot 0)] with s hs hn
    have hs' : 0 < s := hs
    have hn' : Real.log s < 0 := hn
    unfold f
    rw [← mul_div_mul_left _ _ hs'.ne']
    exact div_le_div_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hs'.le hn'.le) (gain_shift_upper hx ht hs')
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot 0)] with s hs hn
  have hs' : 0 < s := hs
  have hn' : Real.log s < 0 := hn
  unfold f
  rw [← mul_div_mul_left (trPair _ _ + _) _ hs'.ne',← add_sub_assoc]
  exact div_le_div_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hs'.le hn'.le) (gain_shift_lower hx ht hs')

end StrongAdditivity.IntegralProbe
