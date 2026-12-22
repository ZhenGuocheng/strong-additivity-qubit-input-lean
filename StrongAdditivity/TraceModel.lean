import StrongAdditivity.PencilSigns
import StrongAdditivity.CenteredSpectrum
import StrongAdditivity.RealPencilJet

/-! # The two boundary expansions of a Hermitian pencil -/

noncomputable section
namespace StrongAdditivity.Reflection
open Polynomial Matrix Filter Topology
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
open scoped ComplexOrder
variable {A B : Matrix ι ι ℂ}

def mainTerm (a b : ℝ) (w z : ℂ) : ℝ :=
  (z^2 * ((a : ℂ) + w * b)).re

def centered (A B : Matrix ι ι ℂ) (w z : ℂ) : ℝ :=
  spectralSum (pencil A B w) (center z)

structure TraceModel (A B : Matrix ι ι ℂ) where
  a : ℝ
  b : ℝ
  c : ℝ
  hc : 0 ≤ c
  approx : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, 0 ≤ z.im → (z = 1 ∨ z*w = 1) →
    mainTerm a b w z ≤ centered A B w z + ‖z‖^2 * (c * logError w) ∧
    (w = 0 ∨ z*w = 1 ∨ (A.PosSemidef ∧ B.PosSemidef ∧ 0 ≤ w.im) →
      centered A B w z ≤ mainTerm a b w z + ‖z‖^2 * (c * logError w))

theorem Cluster.upper_aligned (H : Cluster A B) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, 0 ≤ z.im → (z = 1 ∨ z*w = 1) →
    (w = 0 ∨ z*w = 1 ∨ (A.PosSemidef ∧ B.PosSemidef ∧ 0 ≤ w.im)) →
    ∀ x ∈ spectrum ℂ (pencil A B w), H.radius < |x.re| → 0 ≤ x.re * (z*x).im := by
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), A.PosSemidef → B.PosSemidef → 0 ≤ w.im →
      ∀ x ∈ spectrum ℂ (pencil A B w), H.radius < |x.re| → 0 ≤ x.re * ((1 : ℂ)*x).im := by
    by_cases h : A.PosSemidef ∧ B.PosSemidef
    · exact (H.near_sign h.1 h.2).mono fun _ hw _ _ => hw
    exact Eventually.of_forall fun _ h1 h2 => (h ⟨h1,h2⟩).elim
  filter_upwards [H.far_sign ha hb,hn] with w hw hn'
  intro z hz h1 h2
  rcases h1 with rfl|h
  · rcases h2 with h|h|⟨hc,hd,h⟩
    · subst w
      intro x hx _
      simp only [pencil,zero_smul,add_zero] at hx
      simp [spec_real ha hx]
    · exact hw _ h hz
    · exact hn' hc hd h
  · exact hw z h hz

theorem approx_terms (H : Cluster A B) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, 0 ≤ z.im → (z = 1 ∨ z*w = 1) →
      (z^2 * H.localSum w).re ≤ centered A B w z + ‖z‖^2 * (C * logError w) ∧
      (w = 0 ∨ z*w = 1 ∨ (A.PosSemidef ∧ B.PosSemidef ∧ 0 ≤ w.im) →
        centered A B w z ≤ (z^2 * H.localSum w).re + ‖z‖^2 * (C * logError w)) := by
  obtain ⟨K,hk,h⟩ := center_small H.bound H.bpos
  refine ⟨Fintype.card ι * K, by positivity, ?_⟩
  filter_upwards [H.in_region ha,H.near,H.far_sign ha hb,H.upper_aligned ha hb]
    with w hr hn hf hu
  intro z hz h1
  have h0 : z ≠ 0 := by rintro rfl; simp at h1
  have ht : 0 ≤ ‖z‖^2 * (K * logError w) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hk.le (logError_nonneg _))
  rw [show ‖z‖^2 * (Fintype.card ι * K * logError w) =
    Fintype.card ι * (‖z‖^2 * (K * logError w)) by ring]
  constructor
  · apply sum_re_error
    intro x hx
    rcases hr hx with hg|hg
    · have he := (abs_le.mp (h w x z (hn _ hx hg))).1
      rw [sectionLog,ite_eq_left hg,mul_zero,zero_re]
      linarith
    · apply le_add_of_le_of_nonneg _ ht
      rcases h1 with rfl|h1
      · exact center_lower H.pos hg
      exact (center_ident H.pos hg hz h0 (hf z h1 hz x hx hg)).ge
  · intro h2
    apply sum_re_upper
    intro x hx
    rcases hr hx with hg|hg
    · rw [sectionLog,ite_eq_left hg,mul_zero,zero_re,zero_add]
      exact (abs_le.mp (h w x z (hn _ hx hg))).2
    · exact le_add_of_le_of_nonneg (center_ident H.pos hg hz h0 (hu z hz h1 h2 _ hx hg)).le ht

theorem trace_model (ha : A.IsHermitian) (hb : B.IsHermitian) : Nonempty (TraceModel A B) := by
  obtain ⟨H⟩ := cluster ha B
  obtain ⟨a,b,K,hk,h⟩ := real_jet (H.analytic ha) (H.real_sum ha hb)
  obtain ⟨C,hc,hc'⟩ := approx_terms H ha hb
  refine ⟨⟨a,b,C+K,add_nonneg hc hk,?_⟩⟩
  filter_upwards [h,hc'] with w hw ht
  intro z hz h1
  have he := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖z‖)
  rw [← norm_pow,← norm_mul,mul_sub] at he
  have hh := abs_le.mp ((abs_re_le_norm _).trans he)
  rw [sub_re,norm_pow] at hh
  obtain ⟨h2,h3⟩ := ht z hz h1
  unfold mainTerm
  constructor
  · linarith
  · intro h4
    linarith [h3 h4]

theorem TraceModel.base (H : TraceModel A B) : centered A B 0 1 = H.a := by
  have he := H.approx.self_of_nhds 1 (by simp) (Or.inl rfl)
  apply le_antisymm
  · simpa [mainTerm,logError] using he.2 (Or.inl rfl)
  · simpa [mainTerm,logError] using he.1

theorem TraceModel.near (H : TraceModel A B) :
    ∀ᶠ w in 𝓝 (0 : ℂ), H.a + w.re * H.b ≤ centered A B w 1 + H.c * logError w ∧
    (A.PosSemidef → B.PosSemidef → 0 ≤ w.im →
      centered A B w 1 ≤ H.a + w.re * H.b + H.c * logError w) := by
  filter_upwards [H.approx] with w hw
  have he := hw 1 (by simp) (Or.inl rfl)
  constructor
  · simpa [mainTerm] using he.1
  · intro ha hb hi
    simpa [mainTerm] using he.2 (Or.inr (Or.inr ⟨ha,hb,hi⟩))

theorem TraceModel.far (H : TraceModel A B) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : ℂ, z*w = 1 → 0 ≤ z.im →
      |centered A B w z - ((z^2).re * H.a + z.re * H.b)| ≤
        H.c * (1 + |Real.log ‖z‖|) := by
  filter_upwards [H.approx] with w hw
  intro z hz hi
  have he := hw z hi (Or.inr hz)
  have h1 := he.1
  have h2 := he.2 (Or.inr (Or.inl hz))
  have ht : mainTerm H.a H.b w z = (z^2).re * H.a + z.re * H.b := by
    have h' : z^2 * ((H.a : ℂ) + w * H.b) = z^2 * H.a + z * H.b := by
      linear_combination z * (H.b : ℂ) * hz
    rw [mainTerm,h']
    simp
  have hg : ‖z‖ ^ 2 * (H.c * logError w) = H.c * (1 + |Real.log ‖z‖|) := by
    have h0 : z ≠ 0 := by intro h; simp [h] at hz
    have hi' : w = z⁻¹ := by apply mul_left_cancel₀ h0; rw [hz,mul_inv_cancel₀ h0]
    rw [logError,hi',norm_inv,Real.log_inv,abs_neg]
    have hne := norm_ne_zero_iff.mpr h0
    field_simp
  rw [ht,hg] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end StrongAdditivity.Reflection
