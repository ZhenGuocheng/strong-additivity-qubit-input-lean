import StrongAdditivity.SixJensen

/-! # Three entries on a row and a column of the six-cycle -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

def cornerBit (e : Tri) : Bool := decide (e ≠ 1)
def cornerSlot (e : Tri) : Slot := (e, cornerBit e)
def cornerPos (e : Tri) := position (cornerSlot e)
def cornerSign (e : Tri) := orientation (cornerBit e)

def corner : EdgeWeights where
  w s := if s.2 = cornerBit s.1 then 1 else 0
  nonneg s := by split <;> norm_num
  norm e := by cases h : cornerBit e <;> simp [h]

theorem corner_entry (ij : Tri × Tri) (k : Tri) :
    corner.frame.matrix ij k = if ij = cornerPos k then cornerSign k else 0 := by
  change (sixIso.matrix * corner.splitIso.matrix) ij k = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (cornerSlot k)]
  · simp [six_entry, cornerPos, cornerSign, EdgeWeights.splitIso, EdgeWeights.factor,
      corner, cornerSlot, ite_mul]
    rfl
  · intro s _ hs
    simp only [EdgeWeights.splitIso, Matrix.of_apply, EdgeWeights.factor, corner]
    split_ifs with h h'
    · exact (hs (Prod.ext h (by simpa only [cornerSlot, ← h] using h'))).elim
    all_goals simp
  · simp

theorem corner_support (i : Tri) :
    cornerPos i = (1,2) ∨ cornerPos i = (0,2) ∨ cornerPos i = (0,1) := by
  revert i
  decide

theorem corner_ent (y : PureVector Tri) :
    ent (liftKet corner.frame y) = signal corner.frame.outputChannel (rootKet (diagProb y.state)) := by
  rw [← edge_signal corner.frame_edge y rfl, signal, output_eq_left, ← liftKet_state]
  rfl

theorem corner_bound (hs : SixBlockEstimate) {D F : Type} [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (y : PureVector (Tri × (D × F))) :
    FilteredBound corner.frame y :=
  filtered_of_six corner _ (six_from_blocks hs _)

end StrongAdditivity
