import StrongAdditivity.RectLabels
import StrongAdditivity.ProbeObjective

/-! # Invariance of the full gain, cost and integrated probes under matched embeddings -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A D B E : Type} [Fintype I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {L R : I → ReferenceIsometry D A}
    {m n : Matching I}
variable {u : Regulation I} {C : CMatrix I}

def Aligned (u : Regulation I) (L R : I → ReferenceIsometry D A) :=
  (∀ i, L (u.row.mate i) = L i) ∧ (∀ i, R (u.col.mate i) = R i)

omit [Nonempty I] in
theorem mass_spread (L R : I → ReferenceIsometry D A) (Y : I → CMatrix D) :
    tupleMass (spread L R Y) = tupleMass Y := by
  simp only [tupleMass,spread,hsInner_isometries]

omit [Nonempty I] [Fintype I] in
theorem sq_spread (L R : I → ReferenceIsometry D A) (Y : I → CMatrix D) (i) :
    hsSq (spread L R Y i) = hsSq (Y i) := by
  rw [hsSq,hsSq,Matrix.trace_mul_comm,Matrix.trace_mul_comm (Y i)]
  exact congrArg Complex.re (hsInner_isometries _ _ (L i) (R i))

omit [Nonempty I] in
theorem Aligned.cost (hl : Aligned u L R) (hc : LinkedCost u.row u.col C)
    (Y : I → CMatrix D) : blockCost C (spread L R Y) = blockCost C Y := by
  unfold blockCost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : C i j = 0
  · rw [he,zero_mul,zero_mul]
  have h₁ : L j = L i := (hc i j he).1.elim (fun h => congrArg L h.symm)
    (fun h => (congrArg L h.symm).trans (hl.1 i))
  have h₂ : R j = R i := (hc i j he).2.elim (fun h => congrArg R h.symm)
    (fun h => (congrArg R h.symm).trans (hl.2 i))
  rw [spread,spread,h₁,h₂,hsInner_isometries]

theorem Aligned.base (hl : Aligned u L R) (hr : RowSupport u.row K)
    (hv : RowSupport u.col (adjBlocks K)) (hc : LinkedCost u.row u.col C)
    (Y : I → CMatrix D) : J₀ K C (spread L R Y) = J₀ K C Y := by
  rw [J₀,J₀,hl.cost hc,G_spread hr hv hl.1 hl.2]
  simp only [spread,G_isometries]

variable [DecidableEq I]

theorem Aligned.value (hl : Aligned u L R) (S : GainMap I)
    (hr : RowSupport u.row S.K) (hv : RowSupport u.col (adjBlocks S.K)) (Y : I → CMatrix D) :
    S.value (spread L R Y) = S.value Y := by
  unfold GainMap.value blockGain
  rw [G_spread hr hv hl.1 hl.2]
  simp only [spread,G_isometries]

theorem Aligned.probes (hl : Aligned u L R) (o : Ordering u) (Y : I → CMatrix D) :
    pairObjective o (spread L R Y) = pairObjective o Y := by
  have hr (i : I) (z : Parameter) : (horizontal u i z).value (spread L R Y) =
      (horizontal u i z).value Y := by
    have hh := row_ok u Bool Bool i (by norm_num : (0:ℝ) < 1/2) le_rfl z
    exact hl.value _ hh.row hh.col Y
  have hv (i : I) (z : Parameter) : (vertical u i z).value (spread L R Y) =
      (vertical u i z).value Y := by
    have hh := col_ok u Bool Bool i (by norm_num : (0:ℝ) < 1/2) le_rfl z
    exact hl.value _ hh.row hh.col Y
  simp only [fee_identity,IntegralProbe.value,probeSum,probeAverage,integrate,hr,hv,sq_spread]

end StrongAdditivity.IntegralProbe
