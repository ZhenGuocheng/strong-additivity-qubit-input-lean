import StrongAdditivity.SupportSandwich

/-! # Insertion of the repeated reference in the two logarithmic differences -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
open IntegralProbe
variable [Nonempty I] {m : Matching I} {d : ℝ}


omit [DecidableEq I] [Nonempty I] in
theorem edge_tuple (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (Z : I → CMatrix A) :
    √(tupleMass (act (fun i => cfc Real.log (reference m Y i)) Z -
      act (fun i => logLeft (Y i)) Z)) ≤ Real.log (1+x⁻¹) * √(tupleMass Z) := by
  have hb := Real.log_nonneg (show 1 ≤ 1+x⁻¹ from le_add_of_nonneg_right (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (tupleMass_nonneg _),tupleMass_eq,tupleMass_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,act,act,← Matrix.sub_mul,← mul_pow]
  exact pow_le_pow_left₀ (HS_nonneg _) ((HS_mul_left _ _).trans
    (mul_le_mul_of_nonneg_right (edge_log_exact hy hx hc i) (HS_nonneg _))) _

def rangeFactor (I : Type) [Fintype I] (a x d : ℝ) :=
  Real.log (upper I) - Real.log ((ratio I a (2/x))⁻¹*d) + Real.log (1+x⁻¹)

variable {s : ℝ}

/-- The factor `s` restores the scale inside the logarithm. The common factor on
both terms outside the logarithm is put back in the final estimate. -/
def left (S : GainMap I) (s : ℝ) (Y Z : I → CMatrix A) :=
  logLeft (s • combine S.K Y) * combine S.K Z - combine S.K (fun i => logLeft (Y i) * Z i)

def right (S : GainMap I) (s : ℝ) (Y Z : I → CMatrix A) :=
  combine S.K Z * logRight (s • combine S.K Y) - combine S.K (fun i => Z i * logRight (Y i))

omit [Nonempty I] in
theorem left_adj (S : GainMap I) (s : ℝ) (Y Z : I → CMatrix A) :
    left S.adj s (adjBlocks Y) (adjBlocks Z) = (right S s Y Z)ᴴ := by
  rw [left,right,conjTranspose_sub,conjTranspose_mul,(logRight_herm _).eq,
    ← combine_adj S.K (fun i => Z i * logRight (Y i))]
  dsimp only [GainMap.adj]
  rw [combine_adj,combine_adj]
  congr 1
  · change logLeft (s • (combine S.K Y)ᴴ) * (combine S.K Z)ᴴ =
      logRight (s • combine S.K Y) * (combine S.K Z)ᴴ
    simp only [logLeft,logRight,conjTranspose_smul,star_trivial,conjTranspose_conjTranspose]
  unfold logLeft logRight
  apply congrArg (combine (adjBlocks S.K))
  funext i
  simp only [adjBlocks,conjTranspose_conjTranspose,conjTranspose_mul]
  rw [show (cfc Real.log ((Y i)ᴴ * Y i))ᴴ = _ from (logRight_herm (Y i)).eq]
  rfl

theorem range_log (S : GainMap I) (hg : GramControl S.K a)
    (ha : 0 < a) (ha' : a ≤ 1) (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i)
    (hr : RowSupport m S.K) (hd : 0 < d) (hd' : d ≤ 1)
    (hf : d • activePart (total S.K) ≤ total S.K)
    (hs : 1 ≤ s) (hs' : s ≤ 2) (Z : I → CMatrix A) :
    HS (left S s Y Z) ≤ rangeFactor I a x d * √(tupleMass Z) := by
  obtain ⟨L,hl,hL⟩ := reference_lift hr hy
  have hk (i : I) : hsSq (S.K i) ≤ 1 := (S.orthogonal.weight i).trans_le (S.bounded i)
  obtain ⟨h₁,h₂⟩ := sandwich hg ha ha' hy hx hx' hc hl hL hk hf hs hs'
  have hb := ratio_large (I := I) ha ha' ((le_div_iff₀ hx).mpr (by linarith) : 1 ≤ 2/x)
  have hu := mul_pos (inv_pos.mpr (zero_lt_one.trans_le hb)) hd
  have hv := (mul_le_of_le_one_right (inv_nonneg.mpr (zero_le_one.trans hb)) hd').trans
    (inv_le_one_of_one_le₀ hb)
  have ht := support_log hy hl hL hu hv (upper_one I) h₁ h₂ Z
  have hp := sub_nonneg.mpr ((Real.log_nonpos hu.le hv).trans (Real.log_nonneg (upper_one I)))
  have h₃ := ht.trans (mul_le_mul_of_nonneg_left (S.orthogonal.HS_le S.bounded Z) hp)
  have hw := (S.orthogonal.HS_le S.bounded _).trans (edge_tuple hy hx hc Z)
  rw [combine_sub] at hw
  unfold left rangeFactor
  rw [add_mul]
  exact (HS_triangle _ _ _).trans (add_le_add h₃ hw)


/-- Where the range estimate fits the uniform integration budget we use it directly.
For arbitrarily small coefficient gaps use the coefficient-weighted refinement. -/
theorem uniform_row (S : GainMap I) (hg : GramControl S.K a)
    (ha : 0 < a) (ha' : a ≤ 1) (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i)
    (hr : RowSupport m S.K) (Z : I → CMatrix A) :
    HS (S.leftLog Y Z) ≤ logFactor I (Fintype.card S.B) a x * √(tupleMass Z) := by
  by_cases h : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d • activePart (total S.K) ≤ total S.K ∧
      rangeFactor I a x d ≤ logFactor I (Fintype.card S.B) a x
  · obtain ⟨d,hd,hd',hf,hb⟩ := h
    have h₁ := range_log S hg ha ha' hy hx hx' hc hr hd hd' hf le_rfl one_le_two Z
    rw [left,one_smul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
  exact row_log S hg ha ha' hy hx hx' hc hr Z

theorem uniform_col (S : GainMap I) (hg : GramControl (adjBlocks S.K) a)
    (ha : 0 < a) (ha' : a ≤ 1) (hy : ∀ i, (colG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • colG Y (m.mate i) ≤ colG Y i)
    (hr : RowSupport m (adjBlocks S.K)) (Z : I → CMatrix A) :
    HS (S.rightLog Y Z) ≤ logFactor I (Fintype.card S.E) a x * √(tupleMass Z) := by
  have he (i : I) : rowG (adjBlocks Y) i = colG Y i := by
    rw [rowG,colG,adjBlocks,conjTranspose_conjTranspose]
  have h := uniform_row (Y := adjBlocks Y) S.adj hg ha ha' (fun i => (he i).symm ▸ hy i) hx hx'
    (fun i => by rw [he,he]; exact hc i) hr (adjBlocks Z)
  rw [S.adj_leftLog,tupleMass_adj] at h
  exact (HS_adj _).symm.trans_le h

end StrongAdditivity.RelativeLog
