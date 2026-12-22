import StrongAdditivity.UniformDelta
import StrongAdditivity.ContinuousScalar

/-! # The two applications of the uniform approximation error -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}
variable [Nonempty I] {x : PureVector I}

theorem fixed_le_max (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : C.IsHermitian)
    (hx : ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp) :
    fixedScore o (flagged a K) C 1 ≤ Jscalar K C x.amp + delta o K C a := by
  let W := blocks (basisKet (Classical.arbitrary I,(0:Fin 1),(0:Fin 1)))
  have hw : tupleMass W = 1 := blocks_unit _
  obtain ⟨Y,hy,_⟩ := attain_unit o (hk.flag ha ha') hc hw
  let z := fun (j : Fin 1) i => Y i j j
  have hz : diagonalTuple z = Y := by
    funext i
    ext j l
    rw [Subsingleton.elim l j,diagonalTuple,Matrix.diagonal_apply_eq]
  have hm := diagonal_below_max hk hx z
  rw [hz,hy.unit,mul_one] at hm
  rw [hy.fixed]
  have he := (abs_le.mp (error_le_delta o hk ha ha' hc hy.unit)).2
  linarith only [hm,he]

theorem scalar_error (o : Ordering u) (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 < a) (ha' : a ≤ 1/2) (h : CycleData u (flagged a K) C a)
    (hs : SingleCycle u.row u.col)
    (hx : ∀ z : PureVector I, Jscalar K C z.amp ≤ Jscalar K C x.amp)
    {Y : I → CMatrix A} (hy : tupleMass Y = 1) :
    J₀ K C Y ≤ Jscalar K C x.amp + 2 * delta o K C a := by
  have h₁ := best_unit o h.regular.orthogonal C hy
  rw [best_eq_fixed o h ha' hs] at h₁
  have h₂ := fixed_le_max o hk ha.le h.small h.herm hx
  have h₃ := (abs_le.mp (error_le_delta o hk ha.le h.small h.herm hy)).1
  linarith only [h₁,h₂,h₃]

end StrongAdditivity.IntegralProbe
