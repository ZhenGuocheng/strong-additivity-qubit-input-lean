import StrongAdditivity.CurveComparison
import StrongAdditivity.RadialCurve
import Mathlib.Analysis.Convex.Deriv

/-! # The regularized gain is concave along every probability segment -/

noncomputable section
namespace StrongAdditivity
open Matrix Set
open scoped Matrix.Norms.L2Operator

def lawDomain (I : Type) [Fintype I] : Set (I → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

theorem convex_lawDomain (I : Type) [Fintype I] : Convex ℝ (lawDomain I) := by
  intro p hp q hq a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2, mul_one, hab]

def gainSpeed (ε : ℝ) (p r : Slot → ℝ) :=
  regSpeed ε (signedArray p) (radialSpeed p r) - classicalSpeed p r

variable {p : ℝ → Slot → ℝ} {r : Slot → ℝ} {t ε : ℝ}

theorem FaceMotion.gain (h : FaceMotion p r t) (hε : 0 < ε) :
    HasDerivAt (fun s => gainAt ε (p s)) (gainSpeed ε (p t) r) t :=
  (deriv_regG hε h.amplitudes).sub h.classical

theorem FaceMotion.curvature (h : FaceMotion p r t) (hε : 0 < ε)
    (hp : p t ∈ lawDomain Slot) :
    ∃ c : ℝ, HasDerivAt (fun s => gainSpeed ε (p s) r) c t ∧ c ≤ 0 := by
  let q : Law Slot := ⟨p t, hp⟩
  have h0 : phaseCurve q r 0 = signedArray (p t) :=
    (phaseCurve_zero q r).trans (signedArray_ket q).symm
  obtain ⟨c, hd, hc⟩ := compare_curves hε h.amplitudes h.speeds
    (phaseCurve_deriv q r) (phaseSpeed_deriv q r) h0 (phaseSpeed_zero q r)
    (phaseCurve_maximum q r hε.le)
  exact ⟨_, hd.sub h.classical_second, sub_nonpos.mpr (hc.trans_eq h.energy)⟩

def segmentLaw (p q : Slot → ℝ) (t : ℝ) := (1 - t) • p + t • q

theorem segment_face {p q : Slot → ℝ} (hp : p ∈ lawDomain Slot)
    (hq : q ∈ lawDomain Slot) (ht : t ∈ Ioo (0 : ℝ) 1) :
    FaceMotion (segmentLaw p q) (q - p) t := by
  intro i
  simp only [segmentLaw, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hi : p i = 0 ∧ q i = 0
  · right
    simp [hi.1, hi.2]
  left
  constructor
  · have hh := (((hasDerivAt_id' t).const_sub 1).mul_const (p i)).add
      ((hasDerivAt_id' t).mul_const (q i))
    convert! hh using 1
    ring
  · obtain ⟨ht,ht'⟩ := ht
    rcases (hp.1 i).eq_or_lt with h | h
    · have hu : 0 < q i := lt_of_le_of_ne (hq.1 i) fun he => hi ⟨h.symm, he.symm⟩
      rw [← h, mul_zero, zero_add]
      exact mul_pos ht hu
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') h) (mul_nonneg ht.le (hq.1 i))

theorem segment_concave {p q : Slot → ℝ} (hp : p ∈ lawDomain Slot)
    (hq : q ∈ lawDomain Slot) (hε : 0 < ε) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => gainAt ε (segmentLaw p q t)) := by
  let v := fun t => gainSpeed ε (segmentLaw p q t) (q - p)
  have hf (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :=
    segment_face hp hq (show t ∈ Ioo (0 : ℝ) 1 by rwa [interior_Icc] at ht)
  have hv (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivAt v (deriv v t) t ∧ deriv v t ≤ 0 := by
    have hm : segmentLaw p q t ∈ lawDomain Slot :=
      convex_lawDomain Slot hp hq (sub_nonneg.mpr (interior_subset ht).2)
        (interior_subset ht).1 (sub_add_cancel _ _)
    obtain ⟨c,hc,hn⟩ := (hf t ht).curvature hε hm
    have hh : HasDerivAt v c t := hc
    rw [hh.deriv]
    exact ⟨hh, hn⟩
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := v) (f'' := deriv v) (convex_Icc ..)
    (continuous_gainAt continuous_const (by unfold segmentLaw; fun_prop)).continuousOn
    (fun t ht => ((hf t ht).gain hε).hasDerivWithinAt)
    (fun t ht => (hv t ht).1.hasDerivWithinAt) (fun t ht => (hv t ht).2)

end StrongAdditivity
