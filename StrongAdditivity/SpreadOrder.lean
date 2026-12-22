import StrongAdditivity.BlochPlane
import StrongAdditivity.XLogX
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Ordering qubit trace entropies by their spectral spread -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

theorem phi_pair {a b c d : ℝ} (hd : 0 ≤ d) (h : b ≤ a) (hac : a ≤ c) (he : a+b=c+d) :
    phi a + phi b ≤ phi c + phi d := by
  have hb : d ≤ b := by linarith
  rcases (hb.trans (h.trans hac)).eq_or_lt with e|e
  · have h1 : a = c := by linarith
    have h2 : b = d := by linarith
    rw [h1,h2]
  let u := (a-d)/(c-d)
  let v := (c-a)/(c-d)
  have hp := sub_pos.mpr e
  have hu : 0 ≤ u := div_nonneg (by linarith) hp.le
  have hv : 0 ≤ v := div_nonneg (by linarith) hp.le
  have hs : u+v = 1 := by
    rw [show u+v = ((a-d)+(c-a))/(c-d) from (add_div _ _ _).symm]
    rw [div_eq_iff hp.ne']
    ring
  have h1 : u*c + v*d = a := by unfold u v; field_simp; ring
  have h2 : u*d + v*c = b := by
    have hc := congrArg (· * (c+d)) hs
    linarith
  have hc : 0 ≤ c := hd.trans e.le
  have hf : ConvexOn ℝ (Ici 0) phi := Real.convexOn_mul_log
  have h3 := hf.2 (mem_Ici.mpr hc) (mem_Ici.mpr hd) hu hv hs
  have h4 := hf.2 (mem_Ici.mpr hd) (mem_Ici.mpr hc) hu hv hs
  simp only [smul_eq_mul,h1,h2] at h3 h4
  linarith [congrArg (· * (phi c + phi d)) hs]

theorem spread_order {A B : Q} (hm : massQ A = massQ B) (hr : rad A ≤ rad B) (hb : cone B) :
    phi (hi A) + phi (lo A) ≤ phi (hi B) + phi (lo B) := by
  apply phi_pair
  · exact div_nonneg (sub_nonneg.mpr hb) (by norm_num)
  · unfold hi lo
    linarith [rad_nn A]
  · unfold hi
    linarith
  · rw [rad_sum,rad_sum,hm]

end StrongAdditivity.Bloch
