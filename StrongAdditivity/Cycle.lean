import StrongAdditivity.EdgeRoof

/-!
# Six positions in a three-by-three array

A label `(e,b)` indicates one of the two orientations of the edge opposite
vertex `e`. The forward orientation is positive and the reverse orientation
negative. Each off-diagonal column therefore has opposite signs.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

abbrev Slot := Tri × Bool

def position (s : Slot) : Tri × Tri :=
  if s.2 then (s.1 + 1, s.1 + 2) else (s.1 + 2, s.1 + 1)

theorem position_injective : Function.Injective position := by
  unfold Function.Injective
  decide

theorem position_edge (s : Slot) : OnEdge s.1 (position s).1 (position s).2 := by
  revert s
  decide

theorem position_covers : ∀ i j : Tri, i ≠ j → ∃ s, position s = (i,j) := by decide

theorem column_sign : ∀ s t : Slot, s ≠ t → (position s).2 = (position t).2 → s.2 ≠ t.2 := by
  decide

def sixIso : ReferenceIsometry Slot (Tri × Tri) :=
  ReferenceIsometry.ofInjective position position_injective

theorem six_entry (s : Slot) (p : Tri × Tri) :
    sixIso.matrix p s = if p = position s then 1 else 0 := rfl

theorem six_lift (x : PureVector Slot) (s : Slot) :
    (liftKet sixIso x).amp (position s) = x.amp s := by
  simp only [liftKet, Matrix.mulVec, dotProduct, six_entry, position_injective.eq_iff,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem six_zero (x : PureVector Slot) (i : Tri) : (liftKet sixIso x).amp (i, i) = 0 := by
  have hn (s : Slot) : (i,i) ≠ position s := by
    intro he
    exact (position_edge s).1 (by rw [← he])
  simp [liftKet, Matrix.mulVec, dotProduct, six_entry, hn]

def orientation (b : Bool) : ℂ := if b then 1 else -1

@[simp] theorem orientation_unit (b : Bool) : star (orientation b) * orientation b = 1 := by
  cases b <;> simp [orientation]

def signedRoot (p : Law Slot) : PureVector Slot :=
  liftKet (phaseIso (fun s : Slot => orientation s.2) (fun s => orientation_unit s.2)) (rootKet p)

theorem signedRoot_amp (p : Law Slot) (s : Slot) :
    (signedRoot p).amp s = orientation s.2 * (Real.sqrt (p s) : ℂ) := by
  simp [signedRoot, phaseIso, liftKet, rootKet, Matrix.mulVec_diagonal]

@[simp] theorem orientation_norm (b : Bool) : Complex.normSq (orientation b) = 1 := by
  cases b <;> simp [orientation]

theorem signedRoot_diag (p : Law Slot) : diagProb (signedRoot p).state = p := by
  apply Subtype.ext
  funext s
  change diagProb (signedRoot p).state s = p s
  rw [diag_ket, signedRoot_amp, map_mul, orientation_norm, one_mul, Complex.normSq_ofReal,
    ← sq, Real.sq_sqrt (p.nonneg s)]

structure EdgeWeights where
  w : Slot → ℝ
  nonneg : ∀ s, 0 ≤ w s
  norm : ∀ e, ∑ b, (w (e,b)) ^ 2 = 1

namespace EdgeWeights

def factor (a : EdgeWeights) (s : Slot) := orientation s.2 * (a.w s : ℂ)

theorem normSq_factor (a : EdgeWeights) (s : Slot) :
    Complex.normSq (a.factor s) = a.w s ^ 2 := by
  rw [factor, map_mul, orientation_norm, one_mul, Complex.normSq_ofReal, sq]

theorem factor_sum (a : EdgeWeights) (e : Tri) :
    ∑ b, star (a.factor (e,b)) * a.factor (e,b) = 1 := by
  have he (s : Slot) : star (a.factor s) * a.factor s = ((a.w s ^ 2 : ℝ) : ℂ) := by
    rw [← normSq_factor, mul_comm]
    exact Complex.mul_conj _
  simp_rw [he]
  rw [← Complex.ofReal_sum, a.norm, Complex.ofReal_one]

def splitIso (a : EdgeWeights) : ReferenceIsometry Tri Slot where
  matrix := Matrix.of fun s e => if s.1 = e then a.factor s else 0
  isometry := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simpa using a.factor_sum i
      · simp [h]
    · intro e _ h
      simp [h]
    · simp

def frame (a : EdgeWeights) := sixIso.comp a.splitIso

theorem frame_edge (a : EdgeWeights) : EdgeFrame a.frame := by
  intro e i j h
  by_contra hn
  apply h
  change (sixIso.matrix * a.splitIso.matrix) (i,j) e = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [six_entry, splitIso, Matrix.of_apply]
  split_ifs with hp he
  · exact (hn (by rw [← he]; simpa [← hp] using position_edge s)).elim
  all_goals simp

/-- The positive diagonal scaling of the skew-symmetric space. -/
def scaled (d : Tri → ℝ) (hd : ∀ i, 0 < d i) : EdgeWeights where
  w s := d (position s).1 / Real.sqrt (d (s.1 + 1) ^ 2 + d (s.1 + 2) ^ 2)
  nonneg s := div_nonneg (hd _).le (Real.sqrt_nonneg _)
  norm e := by
    have hp : 0 < d (e+1) ^ 2 + d (e+2) ^ 2 :=
      add_pos (sq_pos_of_pos (hd _)) (sq_pos_of_pos (hd _))
    simp only [Fintype.sum_bool, position, Bool.false_eq_true, ite_true, ite_false, div_pow]
    rw [← add_div, Real.sq_sqrt hp.le, div_self hp.ne']

end EdgeWeights
end StrongAdditivity
