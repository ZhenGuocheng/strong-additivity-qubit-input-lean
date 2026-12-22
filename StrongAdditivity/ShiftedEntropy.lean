import StrongAdditivity.PhaseBase
import StrongAdditivity.LinkPenalty

/-! # Supporting hyperplanes at a positive shift of a singular matrix -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}

theorem shift_frame {U : BasisU A} {d : A → ℝ} (h : inFrame U X = realDiag d) (s : ℝ) :
    inFrame U (X + s • (1 : CMatrix A)) = realDiag (fun i => d i+s) := by
  rw [inFrame_add,h,inFrame_smul,inFrame_one]
  ext i j
  by_cases he : i = j <;> simp [he,realDiag,Complex.real_smul]

theorem g_log_pair (hx : X.IsHermitian) : g X = trPair X (cfc Real.log X) := by
  let U := hx.eigenvectorUnitary
  rw [g_spectral hx,trPair,← inFrame_trace U,inFrame_mul,
    frame_cfc (hermitian_frame hx),hermitian_frame hx,realDiag_mul]
  simp only [realDiag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re,phi]

theorem log_shift_pair (hx : 0 ≤ X) (hs : 0 < s) :
    g X ≤ trPair X (cfc Real.log (X + s • (1 : CMatrix A))) := by
  have hp := nonneg_iff_posSemidef.mp hx
  let U := hp.isHermitian.eigenvectorUnitary
  rw [g_spectral hp.isHermitian,trPair,← inFrame_trace U,inFrame_mul,
    frame_cfc (shift_frame (hermitian_frame hp.isHermitian) s),hermitian_frame hp.isHermitian,
    realDiag_mul]
  simp only [realDiag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re,phi]
  apply Finset.sum_le_sum
  intro i _
  rcases (hp.eigenvalues_nonneg i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h (le_add_of_nonneg_right hs.le)) h.le

theorem supporting_psd (hx : X.PosDef) (ht : 0 ≤ T) :
    trPair (cfc Real.log X + 1) (T-X) ≤ g T - g X := by
  have h := (g_shift_limit ht).sub_const (g X)
  let M := cfc Real.log X + 1
  have hh : Tendsto (fun t : ℝ => trPair M (T-X) + t * trPair M 1) (𝓝[>] 0)
      (𝓝 (trPair M (T-X))) := by
    simpa using! ((continuous_const (y := trPair M (T-X))).add
      (continuous_id'.mul (continuous_const (y := trPair M 1)))).continuousWithinAt (x := (0:ℝ))
        (s := Ioi 0) |>.tendsto
  refine le_of_tendsto_of_tendsto hh h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hu := g_supporting hx (shifted_pd ht ht')
  change trPair M _ ≤ _ at hu
  rw [add_sub_right_comm,trPair_add,trPair_smul] at hu
  exact hu

theorem gain_shift_lower (hx : 0 ≤ X) (ht : 0 ≤ T) (hs : 0 < s) :
    s * (trPair T (cfc Real.log (X + s • (1 : CMatrix A))) + T.trace.re -
      (Fintype.card A : ℝ)) ≤ g (X + s • T) - g X := by
  let S := X + s • (1 : CMatrix A)
  have hp : S.PosDef := shifted_pd hx hs
  have hh := supporting_psd hp (add_nonneg hx (smul_nonneg hs.le ht))
  have he : X + s • T - S = s • T - s • (1 : CMatrix A) := by unfold S; abel
  rw [he,trPair_sub,trPair_smul,trPair_smul,trPair_comm _ T,trPair_comm _ (1 : CMatrix A),
    trPair_add,trPair_add (1 : CMatrix A),g_log_pair hp.isHermitian] at hh
  have ht₁ (D : CMatrix A) : trPair D 1 = D.trace.re := by rw [trPair,Matrix.mul_one]
  have htr : (1 : CMatrix A).trace.re = Fintype.card A := by simp
  rw [ht₁,ht₁,htr,show trPair S (cfc Real.log S) =
    trPair X (cfc Real.log S) + s * trPair 1 (cfc Real.log S) by
      exact (trPair_add_left X (s • (1:CMatrix A)) _).trans (by rw [trPair_smul_left])] at hh
  unfold S at hh
  linarith only [hh,log_shift_pair hx hs]

end StrongAdditivity.IntegralProbe
