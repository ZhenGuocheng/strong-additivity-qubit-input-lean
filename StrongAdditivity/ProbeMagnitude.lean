import StrongAdditivity.ProbeDiagonal

/-! # A uniform bound for each unscaled integral probe -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {Y : I → CMatrix A} (hy : tupleMass Y ≤ 1) (i k : I) (z : Parameter)

theorem amp_small (b : Bool) : amp z b ^ 2 ≤ 1 := by
  cases b
  · exact (first_sq z).trans_le z.1.property.2
  exact (second_sq z).trans_le (by linarith [z.1.property.1])

theorem shear_diagonal (b : Bool) : ((shear z)ᴴ * shear z) b b =
    ((if b then 1 + mix z^2 else 1 : ℝ) : ℂ) := by
  cases b <;> simp [shear,Matrix.mul_apply]
  ring

include hy
omit [DecidableEq I] in
theorem row_gain_bound : |rowGain Y i k z| ≤ 8 := by
  let M := fun b : Bool => (Y (if b then k else i))ᴴ
  let q := fun b : Bool => if b then 1+mix z^2 else 1
  have hp := first_pinch M z (shear z)ᴴ q (fun b => by
    rw [conjTranspose_conjTranspose]; exact shear_diagonal z b)
  have hh (b) : q b * amp z b^2 ∈ Set.Icc (0:ℝ) 2 := by
    have hq : q b ∈ Set.Icc (0:ℝ) 2 := by
      unfold q
      have ht := mix_range z
      split
      · exact ⟨by positivity,by nlinarith [ht.1,ht.2]⟩
      exact ⟨by norm_num,by norm_num⟩
    exact ⟨mul_nonneg hq.1 (sq_nonneg _),(mul_le_of_le_one_right hq.1 (amp_small z b)).trans hq.2⟩
  have hm (b) : hsSq (M b) ≤ 1 := by
    rw [show M b = (Y (if b then k else i))ᴴ from rfl,← HS_sq,HS_adj,HS_sq]
    exact (hsSq_le_mass Y _).trans hy
  have ht := pinched_gain _ M _ hh hm hp
  have he : (rowProbe Y i k z)ᴴ =
      labelOp (fun b => amp z b • M b) * ((shear z)ᴴ ⊗ₖ (1:CMatrix A)) := by
    simp only [rowProbe,diagonalBlocks,conjTranspose_mul,labelOp_adj,
      conjTranspose_kronecker,conjTranspose_one,conjTranspose_smul,star_trivial,M]
  rw [← he,G_adj] at ht
  simpa [rowGain,q,amp,M,G_adj,add_comm] using ht

omit [DecidableEq I] in
theorem col_gain_bound : |colGain Y i k z| ≤ 8 := by
  let M := fun b : Bool => Y (if b then k else i)
  have hp := first_pinch M z (root z) (fun _ => 1) (fun b => by rw [root_gram]; simp [correlation])
  have hh (b) : 1 * amp z b^2 ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity,by linarith [amp_small z b]⟩
  have ht := pinched_gain _ M _ hh (fun _ => (hsSq_le_mass Y _).trans hy) hp
  simpa [colGain,colProbe,diagonalBlocks,M,amp,add_comm] using ht

omit hy in
theorem laplace_mean {f : Parameter → ℝ}
    (hf : Integrable (fun p => probeDensity p * f (coordinates p)) parameterMeasure)
    (h : ∀ z, |f z| ≤ 8) : |iterated f| ≤ 8 := by
  rw [← product_integral hf,weighted]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (show (∫ p, probeDensity p * 8 ∂parameterMeasure) ≤ 8
    by rw [integral_mul_const,probe_mass,one_mul])
  apply integral_mono hf.abs (probe_integrable.mul_const 8)
  intro p
  simp only [abs_mul,abs_of_pos (show 0 < probeDensity p from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

end StrongAdditivity.IntegralProbe
