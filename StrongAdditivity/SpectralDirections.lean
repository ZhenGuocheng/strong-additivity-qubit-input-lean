import StrongAdditivity.CutoffProfile
import StrongAdditivity.SmoothedFunctional

/-! # Uniform bounds for the true direction in the two-copy coefficients -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {S : GainMap I}
variable {Y N W D T : I → CMatrix A} {r c : ℝ} {P : GainMap I → Prop}

structure Directions (P : GainMap I → Prop) (Y D T : I → CMatrix A) (r p : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  regular : 0 < r
  mass : tupleMass Y ≤ 2
  close : √(tupleMass (D-T)) ≤ √(Fintype.card I : ℝ)*p^128
  fit : ∀ S, P S → ∃ Z, S.Fit Y D T Z r
  weak : ∀ S, P S → RelativeGram (combine S.K Y) (combine S.K D) (r/p^128)

theorem directions [Nonempty I] (B E : Type) [Fintype B] [Fintype E]
    (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hv : Actions u Y N W c) (hy : tupleMass Y ≤ 2)
    (he : √(tupleMass (act N Y-revAct W Y)) ≤ √(Fintype.card I : ℝ)*p^128) :
    Directions (Active u B E a p) Y (act N Y) (revAct W Y) (gramFactor I a (c^2)) p := by
  have hr := (pow_pos hv.pos 2).trans_le (gramFactor_ge I ha ha' (sq_nonneg _))
  refine ⟨hp,hp',hr,hy,he,?_,?_⟩
  · rintro S ⟨_,hs⟩
    exact ⟨_,hs.toAdmissible.fit ha ha' hv⟩
  rintro S ⟨_,hs⟩
  have hl := le_div_self hr.le (pow_pos hp 128) (pow_le_one₀ hp.le hp')
  have hf := (hs.toAdmissible.fit ha ha' hv).right
  refine ⟨?_,hf.trans (smul_le_smul_of_nonneg_right hl
    (posSemidef_conjTranspose_mul_self _).nonneg)⟩
  rw [show gramFactor I a (c ^ 2) / p ^ 128 = gramFactor I (a * cutoff p) (c ^ 2) by
    simp only [gramFactor,cutoff,div_eq_mul_inv,_root_.mul_inv_rev]; ring]
  exact hs.weak (sq_nonneg _) hv.left

namespace Directions

variable (h : Directions P Y D T r p)
include h

theorem coefficient_error {k t : ℝ} (hk : 0 < k) (ht : |t| ≤ fullWindow p) {S : GainMap I}
    (hs : P S) :
    |S.flux Y D k t - S.profile Y D t| ≤ k^2 * (2*r^2*(p^16)⁻¹) := by
  obtain ⟨Z,hz⟩ := h.fit S hs
  have hw : S.Relative Y D (r/p^128) :=
    ⟨fun i => (hz.d i).relax (le_div_self h.regular.le (pow_pos h.pos 128)
      (pow_le_one₀ h.pos.le h.small)),h.weak S hs⟩
  have hu : S.RightBound Y D r := ⟨fun i => (hz.d i).right,hz.right⟩
  have hx := (fullWindow_range h.pos (show |-t| ≤ fullWindow p by rwa [abs_neg])).2
  apply (GainMap.flux_fourth hw hu hk t).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ k^2*r^2))
    h.mass (tupleMass_nonneg _) (by positivity)).trans_eq
  ring

theorem moment_error {S : GainMap I} (hs : P S) :
    |(∫ t in (-fullWindow p)..fullWindow p, S.profile Y D t) - S.integratedTerm Y D (fullWindow p)| ≤
      24*p^4*(2*(Fintype.card I : ℝ)+28*r) := by
  obtain ⟨Z,hz⟩ := h.fit S hs
  have hh := GainMap.Fit.cutoff_profile hz (h.weak S hs) h.regular h.pos h.small h.mass h.close
  have ht := GainMap.profile_half (h.weak S hs) hz.d hh.1 h.mass h.regular
    (fullWindow_nonneg h.pos h.small)
  rwa [fullWindow_tail h.pos] at ht

end Directions

end StrongAdditivity.IntegralProbe
