import StrongAdditivity.SmoothSlack
import StrongAdditivity.FullOptimal
import StrongAdditivity.SmoothShares

/-! # The common test for all regularized probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : Level w.scale)

def SmoothControls (a p : ℝ) (j : ℕ) (T : Trial I (w j).A) : Prop :=
  ∀ (S : GainMap I) (b : Bool), RegularComponent u B E a p S b →
    square v j S ≤ T.test S ∧
    hsSq (S.residual (w j).Y (v.D j)) ≤ T.test S

variable {v d} {a : ℝ} {z : ℕ → ℝ}

theorem SmoothSlack.control (h : SmoothSlack v d a z) :
    ∀ᶠ j in atTop, SmoothControls v a (d.rate j) j (smoothTrial v d j (z j)) := by
  filter_upwards [h.bound] with j hj
  intro S b hs
  have hm := hj ⟨⟨S,b,hs.toAdmissible⟩,hs.weak,hs.dual⟩
  simp only [smooth_discrepancy] at hm
  have ht : (smoothTrial v d j (z j)).test S = (smoothTrial v d j 0).test S + z j := by
    simp only [smoothTrial,fullTrial,Trial.test]
    ring
  rw [ht]
  have hx := neg_le_abs ((smoothTrial v d j 0).test S - square v j S)
  have hy := le_abs_self (hsSq (S.residual (w j).Y (v.D j)) - square v j S)
  constructor
  · linarith only [hm,hx,abs_nonneg
      (hsSq (S.residual (w j).Y (v.D j)) - square v j S)]
  · linarith only [hm,hx,hy]

theorem SmoothControls.nonneg {p : ℝ} {j : ℕ} {T : Trial I (w j).A} (h : SmoothControls v a p j T)
    {S : GainMap I} {b : Bool} (hs : RegularComponent u B E a p S b) : 0 ≤ T.test S :=
  (hsSq_nonneg _).trans (h S b hs).1


variable (v) {o : Ordering u} {c : ℝ}
variable [DecidableEq E] (h : CycleData u K C a)

/-- The same nonnegative test is used on the full map, penalties and probes. -/
structure SmoothTests (v : w.Probe) (o : Ordering u) (h : CycleData u K C a) where
  d : Level w.scale
  T : (j : ℕ) → Trial I (w j).A
  radius : ∀ j, 0 ≤ (T j).R
  control : ∀ᶠ j in atTop, SmoothControls v a (d.rate j) j (T j)
  terms : ∀ᶠ j in atTop, SmoothShares o h.regular.orthogonal (d.rate j) (T j).test
  fast : w.scale.Fast (fun j => u.ε⁻¹ * smoothed o h.regular.orthogonal (d.rate j) (T j).test)

theorem smooth_tests [Nonempty I] (ha : a ≤ 1/2) (hm : Maximizing w o c) :
    Nonempty (SmoothTests v o h) := by
  obtain ⟨d,Y,hg⟩ := hm.exact_level v
  obtain ⟨z,hz⟩ := smooth_slack_exists v d h.regular.pos ha hg.compatible
  have hl : ∀ᶠ j in atTop, cutoff (d.rate j) ≤ 1/2 :=
    (d.fast_rate.tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
      fun j hj => (pow_le_of_le_one (d.pos j).le (d.small j) (by decide : 128 ≠ 0)).trans hj.le
  have hs : ∀ᶠ j in atTop, SmoothShares o h.regular.orthogonal (d.rate j) (smoothTrial v d j (z j)).test :=
    (hz.control.and hl).mono fun j hj => smooth_shares o h ha ⟨fun ht => hj.1.nonneg ht⟩
      (d.pos j) (d.small j) hj.2
  have hf := smooth_test_fast v d (smooth_truncations h ha hm d hg) hz.small (hs.mono fun _ hj => hj.positive)
  exact ⟨d,fun j => smoothTrial v d j (z j),fun j => fullWindow_nonneg (d.pos j) (d.small j),hz.control,hs,
    (DecayScale.Moderate.const w.scale u.ε⁻¹).mul_fast hf⟩

end StrongAdditivity.IntegralProbe
