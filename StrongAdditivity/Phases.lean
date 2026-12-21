import StrongAdditivity.Rectangular

/-! # Removing edge phases in dimension three -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- The canonical vector with nonnegative coordinates for a given law. -/
def rootKet (p : Law I) : PureVector I where
  amp i := (Real.sqrt (p i) : ℂ)
  trace_rankOne_eq_one := by
    rw [trace_ket_real, mass_normSq]
    simp_rw [Complex.normSq_ofReal, ← sq, fun i => Real.sq_sqrt (p.nonneg i)]
    rw [p.sum, Complex.ofReal_one]

@[simp] theorem diag_rootKet (p : Law I) : diagProb (rootKet p).state = p := by
  apply Subtype.ext
  funext i
  change diagProb (rootKet p).state i = p i
  rw [diag_ket]
  change Complex.normSq ((Real.sqrt (p i)) : ℂ) = p i
  rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (p.nonneg i)]

theorem phase_exists (z : ℂ) (t : ℝ) (h : Complex.normSq z = t) :
    ∃ u : ℂ, star u * u = 1 ∧ z = u * (Real.sqrt t : ℂ) := by
  subst t
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hp := Complex.normSq_pos.mpr hz
  have hh : (Real.sqrt (Complex.normSq z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  refine ⟨z / (Real.sqrt (Complex.normSq z) : ℂ), ?_, (div_mul_cancel₀ _ hh).symm⟩
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal,
    div_mul_div_comm, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hp.le,
    mul_comm, Complex.mul_conj, div_self (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem ket_phases (x : PureVector I) {p : Law I} (h : diagProb x.state = p) :
    ∃ u : I → ℂ, (∀ i, star (u i) * u i = 1) ∧
      ∀ i, x.amp i = u i * (rootKet p).amp i := by
  have he (i : I) : Complex.normSq (x.amp i) = p i := by rw [← diag_ket, h]
  choose u hu hv using fun i => phase_exists (x.amp i) (p i) (he i)
  exact ⟨u, hu, hv⟩

def phaseIso (u : I → ℂ) (h : ∀ i, star (u i) * u i = 1) : ReferenceIsometry I I where
  matrix := Matrix.diagonal u
  isometry := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun i => star (u i) * u i) = 1
    simp_rw [h]
    exact Matrix.diagonal_one

theorem G_phases (X Y : Matrix B E ℂ) (u : B → ℂ) (v : E → ℂ)
    (hu : ∀ i, star (u i) * u i = 1) (hv : ∀ i, star (v i) * v i = 1)
    (h : ∀ i j, Y i j = u i * X i j * v j) : G Y = G X := by
  let L := phaseIso u hu
  let R := phaseIso (star v) (by intro j; simpa [mul_comm] using hv j)
  have he : Y = L.matrix * X * R.matrixᴴ := by
    ext i j
    simpa [L, R, phaseIso, Matrix.diagonal_mul, Matrix.mul_diagonal] using h i j
  rw [he, G_isometries]

abbrev Tri := Fin 3

/-- Edge `e` is opposite vertex `e`. Its two positions are `(e+1,e+2)` and
`(e+2,e+1)`, with indices taken modulo three. -/
abbrev OnEdge (e i j : Tri) : Prop := i ≠ j ∧ e ≠ i ∧ e ≠ j

def EdgeFrame (V : ReferenceIsometry Tri (Tri × Tri)) : Prop :=
  ∀ e i j, columns V e i j ≠ 0 → OnEdge e i j

theorem tri_phases (r : Tri → ℂ) (hr : ∀ e, star (r e) * r e = 1) :
    ∃ u v : Tri → ℂ, (∀ i, star (u i) * u i = 1) ∧ (∀ j, star (v j) * v j = 1) ∧
      ∀ e i j, OnEdge e i j → r e = u i * v j := by
  let u := fun i => star (r i)
  let v := fun j => r (j + 1) * r (j + 2)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro i
    simpa [u, mul_comm] using hr i
  · intro j
    unfold v
    rw [star_mul, ← mul_assoc, mul_assoc (star _) (star _), hr, mul_one, hr]
  · intro e i j he
    have h : (i = j + 1 ∧ e = j + 2) ∨ (i = j + 2 ∧ e = j + 1) := by
      revert he i e j
      decide
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold u v
      rw [← mul_assoc, hr, one_mul]
    · unfold u v
      rw [mul_comm (r (j + 1)), ← mul_assoc, hr, one_mul]

theorem edge_signal {V : ReferenceIsometry Tri (Tri × Tri)} (hV : EdgeFrame V)
    (x : PureVector Tri) {p : Law Tri} (h : diagProb x.state = p) :
    signal V.outputChannel x = signal V.outputChannel (rootKet p) := by
  obtain ⟨r, hr, hx⟩ := ket_phases x h
  obtain ⟨u, v, hu, hv, hh⟩ := tri_phases r hr
  rw [← neg_inj, ← G_scalarCombine, ← G_scalarCombine]
  apply G_phases _ _ u v hu hv
  intro i j
  simp only [scalarCombine, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hz : columns V e i j = 0
  · simp [hz]
  rw [hx, hh e i j (hV e i j hz)]
  ring

end StrongAdditivity
