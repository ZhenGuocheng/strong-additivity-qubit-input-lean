import StrongAdditivity.LinkPaths
import StrongAdditivity.ActionRepresentatives
import StrongAdditivity.FourierTransport

/-! # Transport of the compatible family along arbitrary paths by Lemma S5 -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

theorem step_action (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (m : LinkKind) (i : I) (ht : BoundedFreq τ)
    {H : w.Family} (hH : w.Compatible H) :
    ((w.frequencyBridge m i τ).push (H i)).Same (H (neighbor u m i)) := by
  let k := neighbor u m i
  let f := w.frequencyBridge m i τ
  obtain ⟨N,W,hN,hi,hk⟩ := hH.representatives i
  obtain ⟨R,hr⟩ := ht
  have he := hm.fourier_transport h ha hN m i hr
  have ht : w.scale.Near (N k * w.propagator m k i τ * w.block i)
      (w.propagator m k i τ * N i * w.block i) := by
    apply near_root_iff.mp
    rw [DecayScale.Near,← sub_mul]
    exact he
  rw [hi] at ht
  have hg := (hk k).right f.toWire.right
  rw [mul_assoc,mul_assoc,← f.toWire.map,← mul_assoc,← mul_assoc] at hg
  rw [Bridge.push_iff,Wire.Same]
  change w.scale.Near (f.toWire.L * (H i).L * w.block i) ((H k).L * f.toWire.L * w.block i)
  have hf : f.toWire.L = w.propagator m k i τ := frequencyBridge_L _ _ _ _
  rw [hf] at hg ⊢
  exact ht.symm.trans hg

theorem FrequencyPath.transport (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) {n : ℕ} (hp : w.FrequencyPath i k n P) :
    ∃ f : w.UnitTransport i k, f.V = P := by
  induction hp with
  | nil i => exact ⟨.refl w i,rfl⟩
  | step m i τ ht =>
    have hu : UnitarySeq (w.frequencyBridge m i τ).toWire.L := by
      rw [frequencyBridge_L]
      exact propagator_unit _ _ _ _ _
    exact ⟨⟨w.frequencyBridge m i τ,hu,fun _ => step_action h ha hm m i ht⟩,frequencyBridge_L _ _ _ _⟩
  | comp _ _ ih ih' =>
    obtain ⟨f,rfl⟩ := ih
    obtain ⟨g,rfl⟩ := ih'
    exact ⟨f.comp g,rfl⟩

set_option maxHeartbeats 600000 in
theorem FrequencyPath.action (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) {n : ℕ} (hp : w.FrequencyPath i k n P)
    {N W : w.Operators} (hl : w.LinkActions N W) :
    w.scale.Near (N k * P * rootSeq (w.block i)) (P * N i * rootSeq (w.block i)) := by
  obtain ⟨f,rfl⟩ := hp.transport h ha hm
  rw [near_root_iff]
  have he := f.map hl.family hl.compatible
  rw [Bridge.push_iff,Wire.Same] at he
  change w.scale.Near (f.V * N i * w.block i) (N k * f.V * w.block i) at he
  exact he.symm

end StrongAdditivity.Regulation.Samples
