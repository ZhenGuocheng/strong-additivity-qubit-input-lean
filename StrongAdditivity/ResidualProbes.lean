import StrongAdditivity.AveragedSquare
import StrongAdditivity.SmoothShares
import StrongAdditivity.DefectIntegrable

/-! # Selecting the two probe integrals from the full squared residual -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {v : w.Probe} {d : Level w.scale} {F : ℕ → Average I} {M : ℕ → CMatrix I} {a : ℝ}
    {o : Ordering u} {c : ℝ}

theorem squared_probe {j : ℕ} {S : Parameter → GainMap I} {f : Parameter → ℝ}
    (hf : FiniteIntegral f)
    (he : ∀ p, f (coordinates p) = 4 * hsSq ((S (coordinates p)).residual (w j).Y (v.D j))) :
    |iterated f| = 4 * probeAverage S (fun X => hsSq (X.residual (w j).Y (v.D j))) := by
  have hp (p : ℝ × ℝ) : 0 ≤ probeDensity p := (Real.exp_pos _).le
  rw [← product_integral hf,weighted,abs_of_nonneg]
  · unfold probeAverage integrate
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only
    rw [he,mul_left_comm]
  apply integral_nonneg
  intro p
  dsimp only [Pi.zero_apply]
  rw [he]
  exact mul_nonneg (hp p) (mul_nonneg (by norm_num) (hsSq_nonneg _))

variable [DecidableEq E] [Nonempty I]

theorem residual_probes (v : w.Probe) (h : CycleData u K C a)
    (ha : a ≤ 1/2) (hm : Maximizing w o c) (i : I) :
    (i ∈ o.rows → w.scale.Fast fun j => iterated (rowSquare (w j).Y (v.N j) i (u.row.mate i))) ∧
    (i ∈ o.cols → w.scale.Fast fun j => iterated (colSquare (w j).Y (v.N j) i (u.col.mate i))) := by
  obtain ⟨d,g⟩ := make_problem v h ha hm
  have ht := (DecayScale.Moderate.const w.scale u.ε⁻¹).mul_fast g.residual_small
  have hl : ∀ᶠ j in atTop, cutoff (d.rate j) ≤ 1/2 :=
    (d.fast_rate.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
      fun j hj => (pow_le_of_le_one (d.pos j).le (d.small j) (by decide : 128 ≠ 0)).trans hj.le
  have hx : ∀ᶠ j in atTop, SmoothShares o h.regular.orthogonal (d.rate j)
      (fun S => hsSq (S.residual (w j).Y (v.D j))) :=
    hl.mono fun j hj => smooth_shares o h ha ⟨fun _ => hsSq_nonneg _⟩ (d.pos j) (d.small j) hj
  constructor
  · intro hi
    apply ht.of_bound
    filter_upwards [hx] with j hj
    exact (squared_probe (v := v) (S := horizontal u i) (finite_row v j h.regular.pos ha i)
      (row_square (u.row.ne i).symm (fun l => w.block_unit l j) ((v.actions j).row i))).trans_le
        (hj.shear i hi)
  intro hi
  apply ht.of_bound
  filter_upwards [hx] with j hj
  exact (squared_probe (v := v) (S := vertical u i) (finite_col v j h.regular.pos ha i)
    (col_square (u.col.ne i).symm (fun l => w.block_unit l j) _)).trans_le (hj.root i hi)

end StrongAdditivity.IntegralProbe
