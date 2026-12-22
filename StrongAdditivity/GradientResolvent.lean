import StrongAdditivity.GreenFubini
import StrongAdditivity.ResolventCore

/-! # Resolvent representation of the full gradient and its restriction to a slab -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

omit [DecidableEq A] in
theorem cycle_pair (P R W : CMatrix A) :
    trPair P (R * W * R) = trPair W (R * P * R) := by
  rw [trPair_comm W,trPair,trPair,← Matrix.mul_assoc,Matrix.trace_mul_comm _ R]
  simp only [Matrix.mul_assoc]

theorem kernel_averaged (hx : 0 ≤ X) (he : 0 ≤ E) (P : CMatrix A) (hz : 0 < z) :
    (∫ t in Ioi 0, doubleField X E P t z) = trPair P (kernel X E z) := by
  let Q := green X z * P * green X z
  rw [kernel,cycle_pair]
  change _ = pairing Q (core X E z)
  unfold core
  rw [← (pairing Q).integral_comp_comm (core_int hx he hz)]
  apply integral_congr_ae
  filter_upwards with t
  change doubleField X E P t z = trPair _ Q
  rw [doubleField,green_middle hx _ hz,cycle_pair,trPair_smul_left]

theorem gradient_resolvent (hx : X.PosDef) (he : 0 ≤ E) {P : CMatrix A} (hp : 0 ≤ P) :
    IntegrableOn (fun z => trPair P (kernel X E z)) (Ioi 0) ∧
    (∫ z in Ioi 0, trPair P (kernel X E z)) = trPair P (gradient X E) := by
  obtain ⟨hi,hh⟩ := green_fubini hx he hp
  have hc : EqOn (fun z => ∫ t in Ioi 0, doubleField X E P t z)
      (fun z => trPair P (kernel X E z)) (Ioi 0) :=
    fun _ hz => kernel_averaged hx.posSemidef.nonneg he P hz
  exact ⟨hi.congr_fun hc measurableSet_Ioi,(setIntegral_congr_fun measurableSet_Ioi hc).symm.trans hh⟩

theorem slab_lower {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) (hn : ∀ t, 0 < t → 0 ≤ f t)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : ∀ t ∈ Ioc a b, c ≤ f t) :
    (b-a)*c ≤ ∫ t in Ioi 0, f t := by
  have hs : Ioc a b ⊆ Ioi 0 := fun _ h => ha.trans_lt h.1
  have hp : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hn t ht
  refine le_trans ?_ (setIntegral_mono_set hi hp hs.eventuallyLE)
  have hm := setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hs)
    measurableSet_Ioc hc
  rwa [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_const,smul_eq_mul] at hm

theorem local_kernel_bound (hx : X.PosDef) (he : 0 ≤ E)
    {P : CMatrix A} (hp : 0 ≤ P) {l c : ℝ} (hl : 0 < l)
    (hb : ∀ z ∈ Icc l (2*l), c ≤ trPair P (kernel X E z)) :
    l*c ≤ trPair P (gradient X E) := by
  obtain ⟨hi,hh⟩ := gradient_resolvent hx he hp
  have hm := slab_lower hi
    (fun _ hz => trPair_nonneg hp (kernel_nonneg hx.posSemidef.nonneg he hz))
    hl.le (show l ≤ 2*l by linarith) (fun _ h => hb _ ⟨h.1.le,h.2⟩)
  rwa [show 2*l-l=l by ring,hh] at hm

end StrongAdditivity.IntegralProbe
