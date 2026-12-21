import StrongAdditivity.BandPressure
import StrongAdditivity.BandSum
import StrongAdditivity.ScaleCover
import StrongAdditivity.RapidTail

/-! # Uniform trace tails from compressed logarithmic differences -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E : CMatrix A} {U : BasisU A} {d : A → ℝ} {p q C : ℝ}

theorem green_gap_nonneg (hx : 0 ≤ X) (he : 0 ≤ E) {z : ℝ} (hz : 0 < z) :
    0 ≤ greenGap X E z := by
  apply sub_nonneg.mpr
  exact pd_inv_antitone
    (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp hx) (PosDef.one.smul hz))
    (PosDef.posSemidef_add (nonneg_iff_posSemidef.mp (add_nonneg hx he)) (PosDef.one.smul hz))
    (add_le_add_left (le_add_of_nonneg_right he) _)

theorem BandControl.green (h : BandControl X E U d p q C)
    (hx : X.PosDef) (ht : 0 ≤ E) (he : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i)
    (hp : 1/2 ≤ p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) (hC : 0 < C) (k : ℕ) :
    GreenControl X (p^k • E) (32 * (C*q^k) * ((1-p)⁻¹ + (1-q)⁻¹)) := by
  intro z hz
  have hp₀ : 0 < p := by linarith
  obtain ⟨N,hN⟩ := band_cover d hd hp₀ hp' hz
  let S := (Finset.range N) ×ˢ (Finset.univ : Finset Bool)
  let t := fun j => Finset.univ.filter (fun i => bandEdge p z j ≤ d i ∧ p*d i ≤ bandEdge p z j)
  let b := fun j : ℕ × Bool => 32 * (C*q^k) * (if j.2 then p^j.1 else q^j.1)
  have hc : 1 ≤ ∑ j ∈ S, cut U (t j) := by
    apply cut_cover
    intro i
    obtain ⟨j,hj,hi⟩ := hN i
    exact ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hs (j) : InBand d p (bandEdge p z j) (t j) := fun _ hi => (Finset.mem_filter.mp hi).2
  have hh := smul_nonneg hz.le (green_gap_nonneg hx.posSemidef.nonneg
    (smul_nonneg (pow_nonneg hp₀.le k) ht) hz)
  apply le_trans (sum_compressions hh (P := fun j => cut U (t j)) (b := b)
    (fun j _ => ⟨cut_adjoint _ _, cut_idem _ _⟩) hc (by
      intro j _
      dsimp [b]
      split <;> positivity) ?_)
  · apply smul_le_smul_of_nonneg_right _ zero_le_one
    change (∑ j ∈ S, 32 * (C*q^k) * (if j.2 then p^j.1 else q^j.1)) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (band_series hp₀.le hp' hq.le hq' N) (by positivity)
  rintro ⟨j, _|_⟩ _
  · exact h.below hx ht he hp hp' hq.le hC.le k j hz (hs (j,false))
  · have hl : z ≤ bandEdge p z (j,true) := by
      exact (le_div_iff₀ (pow_pos hp₀ j)).mpr (mul_le_of_le_one_right hz.le (pow_le_one₀ hp₀.le hp'.le))
    have hv := h.above hx ht he hp hq.le hC.le k hz hl (hs (j,true))
    have eq : z / bandEdge p z (j,true) = p^j := by
      simp only [bandEdge, ↓reduceIte]
      field_simp
    rw [eq] at hv
    exact hv

theorem rapid_of_band (hp : 1/2 ≤ p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) (hC : 0 < C)
    {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (X E : CMatrix A)
      (U : BasisU A) (d : A → ℝ), X.PosDef → 0 ≤ E → inFrame U X = realDiag d →
      (∀ i, 0 < d i) → BandControl X E U d p q C →
      ∀ n : ℕ, excess X E (p^n) ≤ B * r^n * E.trace.re := by
  let δ := fun n : ℕ => 32 * (C*q^(n+1)) * ((1-p)⁻¹ + (1-q)⁻¹)
  have hp₀ : 0 < p := by linarith
  have hδ (n) : 0 < δ n := by
    have h₁ := sub_pos.mpr hp'
    have h₂ := sub_pos.mpr hq'
    dsimp [δ]
    positivity
  have ht : Tendsto δ atTop (𝓝 0) := by
    have hn := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
    simpa only [δ, pow_succ, zero_mul, mul_zero] using
      (((hn.mul_const q).const_mul C).const_mul 32).mul_const ((1-p)⁻¹ + (1-q)⁻¹)
  obtain ⟨B,hB,h⟩ := rapid_excess hp₀ hp' hδ ht hr
  refine ⟨B,hB,?_⟩
  intro A _ _ X E U d hx he hu hd hb n
  exact h A X E hx.posSemidef.nonneg he n
    (fun k _ => hb.green hx he hu hd hp hp' hq hq' hC (k+1))

end StrongAdditivity
