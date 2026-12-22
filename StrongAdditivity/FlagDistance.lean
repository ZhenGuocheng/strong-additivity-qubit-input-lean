import StrongAdditivity.FlagOverlap
import StrongAdditivity.ScalarScaling

/-! # Trace distance after adjoining the two private flags -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Kronecker
variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {a : ℝ}

theorem marginal_distance {A T : Type} [Fintype A] [DecidableEq A] [Fintype T]
    [DecidableEq T] (x y : PureVector (A × T)) :
    x.state.marginalA.normalizedTraceDistance y.state.marginalA ≤
      √(1 - x.overlapSq y) := by
  refine le_trans ?_ (x.normalizedTraceDistance_le_sqrt_one_sub_overlapSq y)
  simpa only [Channel.traceOutRight_applyState] using
    (Channel.traceOutRight A T).normalizedTraceDistance_applyState_le x.state y.state

theorem extended_overlap (V W : ReferenceIsometry I (B × E))
    (y : PureVector (I × (D × F))) :
    (extended V y).normalizedTraceDistance (extended W y) ≤
      √(1 - Complex.normSq (hsInner (combine (columns V) (blocks y))
        (combine (columns W) (blocks y)))) := by
  let e := Equiv.prodProdProdComm B E D F
  have hm := marginal_distance ((V.applyPureVector y).reindex e)
    ((W.applyPureVector y).reindex e)
  rw [PureVector.reindex_state,PureVector.reindex_state] at hm
  rw [combine_eq,combine_eq,hsInner_coeff]
  exact hm

theorem OrthogonalMap.combine_norm (hk : OrthogonalMap K (fun _ => 1))
    (y : PureVector (I × (D × F))) :
    hsInner (combine K (blocks y)) (combine K (blocks y)) = 1 := by
  rw [← hk.columns_iso,combine_eq,hsInner_coeff,ket_norm]

theorem OrthogonalMap.flag_distance (hk : OrthogonalMap K (fun _ => 1))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (y : PureVector (I × (D × F))) :
    (extended (hk.flag ha ha').toIso y).normalizedTraceDistance
      (extended (hk.flag le_rfl zero_le_one).toIso y) ≤ √(2*a) := by
  apply (extended_overlap _ _ _).trans
  rw [OrthogonalMap.columns_iso,OrthogonalMap.columns_iso,hk.flag_inner_combine ha',
    hk.combine_norm,mul_one,Complex.normSq_ofReal]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])

end StrongAdditivity
