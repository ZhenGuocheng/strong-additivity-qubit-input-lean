import StrongAdditivity.ScoreScale

/-! # A common upper bound over all square sizes and finite cutoffs -/

noncomputable section
namespace StrongAdditivity.Regulation
open QIT Matrix Set

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    (u : Regulation I) {K : I → Matrix B E ℂ} {C : CMatrix I}

def values (K : I → Matrix B E ℂ) (C : CMatrix I) : Set ℝ :=
  {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Y : I → CMatrix A) (N : ℕ),
    tupleMass Y = 1 ∧ u.score K C N Y = x}

def optimum (K : I → Matrix B E ℂ) (C : CMatrix I) := sSup (u.values K C)

omit [DecidableEq I] [DecidableEq E] in
theorem values_nonempty [Nonempty I] (K : I → Matrix B E ℂ) (C : CMatrix I) :
    (u.values K C).Nonempty := by
  classical
  let y : PureVector (I × (Unit × Unit)) := basisKet (Classical.arbitrary I,(),())
  exact ⟨_,Unit,inferInstance,inferInstance,blocks y,0,blocks_unit y,rfl⟩

theorem values_bdd (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I) :
    BddAbove (u.values K C) := by
  obtain ⟨b,hb⟩ := u.unit_bound hk C
  refine ⟨b,?_⟩
  rintro _ ⟨A,_,_,Y,N,hy,rfl⟩
  exact hb A Y hy N

theorem unit_le_optimum (hk : OrthogonalMap K (fun _ => 1)) (C : CMatrix I)
    {Y : I → CMatrix A} (hy : tupleMass Y = 1) (N : ℕ) :
    u.score K C N Y ≤ u.optimum K C :=
  le_csSup (u.values_bdd hk C) ⟨A,inferInstance,inferInstance,Y,N,hy,rfl⟩

theorem score_le (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian)
    (N : ℕ) (Y : I → CMatrix A) : u.score K C N Y ≤ u.optimum K C * tupleMass Y := by
  rcases (tupleMass_nonneg Y).eq_or_lt with h|h
  · have h₀ := u.score_scale hk hc N Y 0
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0), zero_mul] at h₀
    rw [← h,mul_zero,tupleMass_zero h.symm,h₀]
  let r := (√(tupleMass Y))⁻¹
  have hr : 0 < r^2 := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr h)) _
  have h₁ : r^2 * tupleMass Y = 1 := by
    rw [show r = (√(tupleMass Y))⁻¹ from rfl,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  have h₂ := u.unit_le_optimum hk C ((tupleMass_scale Y r).trans h₁) N
  rw [score_scale u hk hc] at h₂
  apply le_of_mul_le_mul_left _ hr
  rw [mul_left_comm, h₁, mul_one]
  exact h₂

omit [DecidableEq I] [DecidableEq E] in
theorem near_value [Nonempty I] (K : I → Matrix B E ℂ) (C : CMatrix I)
    {η : ℝ} (hη : 0 < η) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Y : I → CMatrix A) (N : ℕ),
      tupleMass Y = 1 ∧ -η < u.adjusted K C (u.optimum K C) N Y := by
  obtain ⟨x,⟨A,_,_,Y,N,hm,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (u.values_nonempty K C)
    (show u.optimum K C - η < u.optimum K C from sub_lt_self _ hη)
  refine ⟨A, inferInstance,inferInstance,Y,N,hm,?_⟩
  rw [adjusted,hm]
  linarith

end StrongAdditivity.Regulation
