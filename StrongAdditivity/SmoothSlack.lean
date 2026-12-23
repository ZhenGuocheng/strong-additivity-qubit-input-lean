import StrongAdditivity.SmoothComparison
import StrongAdditivity.FullLine
import StrongAdditivity.RegularComponent
import StrongAdditivity.TestSlack
import StrongAdditivity.AuxiliaryComparison

/-! # A common bound for the original direction in all smoothed components -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : Level w.scale)

variable {a : ℝ}

structure SmoothComponent (u : Regulation I) (B E : Type) [Fintype B] [Fintype E]
    (a p : ℝ) extends Component u B E a where
  weak : GramControl map.K (a*cutoff p)
  dual : GramControl (adjBlocks map.K) (a/4*cutoff p)

def smooth_discrepancy (j : ℕ) (P : SmoothComponent u B E a (d.rate j)) :=
  |(smoothTrial v d j 0).test P.map - square v j P.map| +
  |hsSq (P.map.residual (w j).Y (v.D j)) - square v j P.map|

variable [Nonempty I]

theorem smooth_discrepancy_bound (ha : 0 < a) (ha' : a ≤ 1) (he : NearActions v d)
    (P : (j : ℕ) → SmoothComponent u B E a (d.rate j)) :
    w.scale.Negligible (fun j => d.rate j ^ 2) (fun j => smooth_discrepancy v d j (P j)) := by
  have h := auxiliary_comparison v d ha ha' he (fun j => (P j).toComponent)
  have hw (j : ℕ) : RelativeGram (combine (P j).map.K (w j).Y) (combine (P j).map.K (v.D j))
      (gramFactor I a (v.b j ^ 2) / d.rate j ^ 128) := by
    have hf := (h.fit j).right
    have hn := gramFactor_ge I ha ha' (sq_nonneg (v.b j))
    have hl : gramFactor I a (v.b j ^ 2) ≤ gramFactor I a (v.b j ^ 2) / d.rate j ^ 128 :=
      le_div_self ((sq_nonneg _).trans hn) (pow_pos (d.pos j) _) (pow_le_one₀ (d.pos j).le (d.small j))
    refine ⟨?_,hf.trans (smul_le_smul_of_nonneg_right hl
      (posSemidef_conjTranspose_mul_self _).nonneg)⟩
    have hh := (P j).weak (sq_nonneg _) (v.actions j).left
    rw [show gramFactor I a (v.b j ^ 2) / d.rate j ^ 128 =
      gramFactor I (a * cutoff (d.rate j)) (v.b j ^ 2) by
      simp only [gramFactor,cutoff,div_eq_mul_inv,_root_.mul_inv_rev]; ring]
    exact hh
  have hj := h.relative_jump ha ha' (fun j => (w j).pos) (fun j => (w j).floor)
    (m := u.row) (m' := u.col) (fun j => (w j).compare)
    (fun j => (P j).ok.row) (fun j => (P j).ok.col)
    (fun j => (P j).weak) (fun j => (P j).dual) he
  have h₁ := ((DecayScale.Moderate.const w.scale 2).mul_negligible (h.smooth_error hw he hj)).add
    (full_line_error v d (S := fun j => (P j).map) (fun j => (P j).ok.factor))
  have h₂ := hj.replace.replace_mass (d.fast_rate.moderate.pow 2)
    (fun j => pow_pos (d.pos j) 2) hj.bounded
  apply DecayScale.Negligible.add
  · apply h₁.mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_abs]
    have ht := full_identity (S := (P j).map) (v.actions j) (P j).ok.row (P j).ok.col
      (d.rate j) 0
    dsimp only at ht
    rw [sub_zero] at ht
    exact (congrArg abs ht).le
  · exact h₂.mono (Eventually.of_forall fun _ => (abs_abs _).le)

structure SmoothSlack (a : ℝ) (z : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ z j
  small : w.scale.Negligible (fun j => d.rate j ^ 2) z
  bound : ∀ᶠ j in atTop, ∀ P : SmoothComponent u B E a (d.rate j), smooth_discrepancy v d j P ≤ z j

theorem smooth_slack_exists (ha : 0 < a) (ha' : a ≤ 1/2) (he : NearActions v d) :
    ∃ z, SmoothSlack v d a z := by
  let i : I := Classical.arbitrary I
  let P (j : ℕ) := (both_probes u B E i ha ha' (d.pos j) (d.small j) (coordinates (0,0))).1
  let _ : ∀ j, Nonempty (SmoothComponent u B E a (d.rate j)) :=
    fun j => ⟨⟨⟨_,true,(P j).toAdmissible⟩,(P j).weak,(P j).dual⟩⟩
  obtain ⟨f,hf,hp,hb⟩ := uniform_majorant
    (fun j (P : SmoothComponent u B E a (d.rate j)) => smooth_discrepancy v d j P / d.rate j^2)
    (fun P => smooth_discrepancy_bound v d ha (by linarith) he P)
  refine ⟨fun j => f j * d.rate j ^ 2,fun j => mul_nonneg (hp j) (sq_nonneg _),?_,?_⟩
  · unfold DecayScale.Negligible
    simpa only [mul_div_cancel_right₀ _ (pow_pos (d.pos _) 2).ne'] using hf
  filter_upwards [hb] with j hj
  intro P
  exact (div_le_iff₀ (pow_pos (d.pos j) 2)).mp ((le_abs_self _).trans (hj P))

end StrongAdditivity.IntegralProbe
