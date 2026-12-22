import StrongAdditivity.EnvelopeScale
import StrongAdditivity.EnvelopeConcavity
import StrongAdditivity.Convex

/-! # Linear upper bounds separating points above the scalar envelope -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def hypograph : Set (Data × ℝ) := {p | p.1 ∈ Ici 0 ∧ p.2 ≤ envelope 0 p.1}

theorem closed_hypograph : IsClosed hypograph := by
  have hc : Continuous (fun x : Data => envelope 0 x) := by
    have hh : Continuous (fun x : Data => ((0 : ℝ),x)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using cont_envelope.comp hh
  exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_le continuous_snd
    (hc.comp continuous_fst))

theorem hypograph_scale {p : Data × ℝ} (hp : p ∈ hypograph) {r : ℝ} (hr : 0 ≤ r) :
    r • p ∈ hypograph := by
  have h1 : 0 ≤ p.1 := hp.1
  have h2 : p.2 ≤ envelope 0 p.1 := hp.2
  exact ⟨smul_nonneg hr h1,(mul_le_mul_of_nonneg_left h2 hr).trans (envelope_scale_le hr _)⟩

theorem price_nonnegative {f : Data × ℝ →L[ℝ] ℝ} {u : ℝ}
    (hu : ∀ p ∈ hypograph, u < f p) {p : Data × ℝ} (hp : p ∈ hypograph) : 0 ≤ f p := by
  by_contra! hn
  have h0 : (0 : Data × ℝ) ∈ hypograph := ⟨mem_Ici.mpr (le_refl 0),le_of_eq envelope_zero.symm⟩
  have hv : u < 0 := (hu _ h0).trans_eq (map_zero f)
  have h := hu _ (hypograph_scale hp (div_pos_of_neg_of_neg hv hn).le)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at h
  exact lt_irrefl _ h

theorem separate_upper {D : Data} (hd : 0 ≤ D) {s : ℝ} (hs : envelope 0 D < s) :
    ∃ l : Data →ₗ[ℝ] ℝ, l D < s ∧ ∀ X : Data, 0 ≤ X → envelope 0 X ≤ l X := by
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed concave_envelope.convex_hypograph
    closed_hypograph (show (D,s) ∉ hypograph from fun h => hs.not_ge h.2)
  let c := - f (0,1)
  let l := f.toLinearMap.comp (LinearMap.inl ℝ Data ℝ)
  have he (x : Data) (t : ℝ) : f (x,t) = l x - t*c := by
    calc
      f (x,t) = f ((x,(0:ℝ)) + t • ((0:Data),(1:ℝ))) := by simp
      _ = _ := by rw [map_add,map_smul]; simp [c,l]
  have h0 : (0 : Data × ℝ) ∈ hypograph := ⟨mem_Ici.mpr (le_refl 0),le_of_eq envelope_zero.symm⟩
  have h1 := hf.trans (hu _ h0)
  rw [map_zero,he] at h1
  have h2 (X : Data) (hx : 0 ≤ X) : 0 ≤ l X - envelope 0 X * c := by
    rw [← he]
    exact price_nonnegative hu ⟨mem_Ici.mpr hx,le_refl _⟩
  have hp : 0 < c := pos_of_mul_pos_right
    (show 0 < (s-envelope 0 D)*c by linarith [h2 D hd]) (sub_nonneg.mpr hs.le)
  refine ⟨c⁻¹ • l,?_,?_⟩
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_lt_iff₀ hp]
    linarith
  intro X hx
  rw [LinearMap.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hp]
  linarith [h2 X hx]

end StrongAdditivity.Bloch
