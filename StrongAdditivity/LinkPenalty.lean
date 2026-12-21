import StrongAdditivity.MixVariation
import StrongAdditivity.PhaseBand

/-! # Finite symmetric penalties for two neighboring Gram matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {p q r : ℝ} {N : ℕ}

def linkPenalty (p q : ℝ) (N : ℕ) (X E : CMatrix A) :=
  ∑ k ∈ Finset.range N, (q^k)⁻¹ * (mixGain X (p^k • E) + mixGain E (p^k • X))

def linkStep (X E : CMatrix A) (r : ℝ) :=
  logInc X (r • E) + r • logInc X (r⁻¹ • E)

def linkGradient (p q : ℝ) (N : ℕ) (X E : CMatrix A) :=
  ∑ k ∈ Finset.range N, (q^k)⁻¹ • linkStep X E (p^k)

theorem linkPenalty_comm (p q : ℝ) (N : ℕ) (X E : CMatrix A) :
    linkPenalty p q N X E = linkPenalty p q N E X := by
  unfold linkPenalty
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm]

theorem linkStep_order (hx : X.PosDef) (he : 0 ≤ E) (hr : 0 < r) :
    0 ≤ logInc X (r • E) ∧ logInc X (r • E) ≤ linkStep X E r :=
  ⟨logInc_nonneg hx (smul_nonneg hr.le he),le_add_of_nonneg_right
    (smul_nonneg hr.le (logInc_nonneg hx (smul_nonneg (by positivity) he)))⟩

theorem linkGradient_nonneg (hx : X.PosDef) (he : 0 ≤ E) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    0 ≤ linkGradient p q N X E := by
  apply Finset.sum_nonneg
  intro k _
  obtain ⟨ha,hb⟩ := linkStep_order hx he (pow_pos hp k)
  exact smul_nonneg (by positivity) (ha.trans hb)

theorem linkGradient_term (hx : X.PosDef) (he : 0 ≤ E) (hp : 0 < p) (hq : 0 < q)
    (k : ℕ) (hk : k < N) : (q^k)⁻¹ • logInc X (p^k • E) ≤ linkGradient p q N X E := by
  refine (smul_le_smul_of_nonneg_left (linkStep_order hx he (pow_pos hp k)).2
    (inv_nonneg.mpr (pow_nonneg hq.le _))).trans ?_
  unfold linkGradient
  apply Finset.single_le_sum _ (Finset.mem_range.mpr hk)
  intro j _
  obtain ⟨ha,hb⟩ := linkStep_order hx he (pow_pos hp j)
  exact smul_nonneg (by positivity) (ha.trans hb)

omit [DecidableEq A] in
theorem trPair_smul_left (X Y : CMatrix A) (r : ℝ) :
    trPair (r • X) Y = r * trPair X Y := by
  rw [trPair_comm,trPair_smul,trPair_comm]

omit [DecidableEq A] in
theorem trPair_add_left (X Y Z : CMatrix A) : trPair (X+Y) Z = trPair X Z + trPair Y Z := by
  rw [trPair_comm,trPair_add,trPair_comm Z X,trPair_comm Z Y]

omit [DecidableEq A] in
theorem trPair_sum_left {I : Type} (s : Finset I) (F : I → CMatrix A) (Y : CMatrix A) :
    trPair (∑ i ∈ s, F i) Y = ∑ i ∈ s, trPair (F i) Y := by
  rw [trPair,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  rfl

theorem linkStep_variation (hx : X.PosDef) (he : 0 ≤ E) (hr : 0 < r) (hz : Z.IsHermitian)
    (h : ∀ t, (parabola X Z Q t).PosDef) :
    LowerCurve (fun t => mixGain (parabola X Z Q t) (r • E) + mixGain E (r • parabola X Z Q t))
      (trPair (linkStep X E r) (Q - Z * X⁻¹ * Z)) := by
  have hf (t) := mixGain_flip (h t).isHermitian (nonneg_iff_posSemidef.mp he).isHermitian hr
  simp_rw [hf]
  rw [linkStep, trPair_add_left, trPair_smul_left]
  exact (mixGain_variation hx (smul_nonneg hr.le he) hz h).add
    ((mixGain_variation hx (smul_nonneg (by positivity) he) hz h).mul_const hr.le)

theorem linkPenalty_variation (hx : X.PosDef) (he : 0 ≤ E) (hp : 0 < p) (hq : 0 < q)
    (N : ℕ) (hz : Z.IsHermitian) (h : ∀ t, (parabola X Z Q t).PosDef) :
    LowerCurve (fun t => linkPenalty p q N (parabola X Z Q t) E)
      (trPair (linkGradient p q N X E) (Q - Z * X⁻¹ * Z)) := by
  rw [linkGradient,trPair_sum_left]
  unfold linkPenalty
  apply LowerCurve.sum (F := fun k t => (q^k)⁻¹ *
    (mixGain (parabola X Z Q t) (p^k • E) + mixGain E (p^k • parabola X Z Q t)))
  intro k _
  rw [trPair_smul_left]
  exact (linkStep_variation hx he (pow_pos hp k) hz h).mul_const (by positivity)

theorem rapid_of_link (hp : 2/3 ≤ p) (hp' : p < 1) (hpq : p < q) (hq' : q < 1)
    {b : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (X E : CMatrix A),
      X.PosDef → 0 ≤ E → ∀ N : ℕ, (p/q)^N • E ≤ (2*b) • X →
      PhaseBound X (linkGradient p q N X E) b →
      ∀ n : ℕ, excess X E (p^n) ≤ B * r^n * E.trace.re := by
  have hp₀ : 0 < p := by linarith
  have hq := hp₀.trans hpq
  obtain ⟨B,hB,h⟩ := rapid_of_phase hp hp' hpq hq' hb hr
  refine ⟨B,hB,?_⟩
  intro A _ _ X E hx he N hN hf
  exact h A X E _ hx he (linkGradient_nonneg hx he hp₀ hq N) hf N hN
    (linkGradient_term hx he hp₀ hq)

end StrongAdditivity
