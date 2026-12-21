import StrongAdditivity.Diagonal
import StrongAdditivity.ScoreDisplacement

/-! # Comparison to the scalar maximum without normalizing the approximant -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {C : CMatrix I} {x : PureVector I}

omit [Nonempty I] [DecidableEq E] in
theorem J₀_shift_cost (K : I → Matrix B E ℂ) (C : CMatrix I) (r : ℝ) (Y : I → CMatrix A) :
    J₀ K (C+r • 1) Y = J₀ K C Y - r*tupleMass Y := by
  have he : (blockCost (C+r • 1) Y).re = (blockCost C Y).re + r*tupleMass Y := by
    simp only [blockCost,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_ite,
      smul_zero,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte,Complex.add_re,Complex.re_sum,tupleMass,Complex.real_smul,
      mul_one,Complex.re_ofReal_mul,Finset.mul_sum]
  rw [J₀,J₀,he]
  ring

theorem OrthogonalMap.scalar_max (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I) :
    ∃ x : PureVector I, ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp := by
  have hh : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix I) i j := by
    intro i j
    simp only [hk i j, Matrix.one_apply,Complex.ofReal_one]
  exact scalar_maximum (isometryOfFrame K hh) C

theorem diagonal_below_max (hk : OrthogonalMap K (fun _ => 1))
    (hx : ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp) (z : A → I → ℂ) :
    J₀ K C (diagonalTuple z) ≤ Jscalar K C x.amp * tupleMass (diagonalTuple z) := by
  have hh : ∀ i j, hsInner (K i) (K j) = (1 : CMatrix I) i j := by
    intro i j
    simp only [hk i j, Matrix.one_apply,Complex.ofReal_one]
  let V := isometryOfFrame K hh
  rw [J₀_diagonal,tupleMass_diagonal,mul_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  change Jscalar (columns V) C (z j) ≤ _
  rw [Jscalar_normalized,← Jscalar_eq]
  exact mul_le_mul_of_nonneg_left (hx _) (mass_nonneg _)

theorem near_diagonal_upper (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (hx : ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp)
    {Y : I → CMatrix A} {z : A → I → ℂ} (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hd : tupleMass (diagonalTuple z - Y) ≤ η^2) :
    J₀ K C Y - Jscalar K C x.amp * tupleMass Y ≤
      objectiveFactor B (C + Jscalar K C x.amp • 1) * η := by
  let C' := C + Jscalar K C x.amp • (1 : CMatrix I)
  have hh : C'.IsHermitian := by
    simp [C',Matrix.IsHermitian,hc.eq]
  have he := objective_change hk hh hy hm (hd.trans (pow_le_one₀ hη.le hη'))
  have hl := (abs_le.mp he).1
  unfold C' at hl
  rw [J₀_shift_cost,J₀_shift_cost] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hη.le,hd⟩)
    (objectiveFactor_nonneg B C'))
  unfold C'
  linarith only [hl, diagonal_below_max hk hx z]

end StrongAdditivity
