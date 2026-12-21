import StrongAdditivity.SampleDerivative
import StrongAdditivity.LinkWeights

/-! # Differentiating the compatibility equations -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I] {a : ℝ} {P : w.Family}

theorem Compatible.derivative (hp : w.Compatible P) (h : CycleData u K C a)
    (hu : u.Separated) : w.Compatible (w.derive P) := by
  constructor
  · intro i
    let k := u.row.mate i
    have hl := derived_left P (Wire.Same.refl (P i))
    have hk := derived_left P (hp.row_push (show u.row.mate i = k from rfl)).symm
    rw [Bridge.push_L _ _ rfl] at hk
    refine hl.trans (DecayScale.Near.trans ?_ (move_row (u.row.flip i) hk).symm)
    have hc := hp.row_log h hu i
    rw [DecayScale.Near,← sub_mul,rowDiff] at hc
    rw [DecayScale.Near,← sub_mul]
    convert hc using 2
    dsimp only [k]
    simp only [sub_mul,mul_sub]
    abel
  · intro i
    let k := u.col.mate i
    have hl := derived_right P (Wire.Same.refl (P i))
    have hk := derived_right P (hp.col_push (show u.col.mate i = k from rfl)).symm
    rw [Bridge.push_R _ _ rfl] at hk
    refine hl.trans (DecayScale.Near.trans ?_ (move_col (u.col.flip i) hk).symm)
    have hc := hp.col_log h hu i
    rw [DecayScale.Near,← mul_sub,colDiff] at hc
    rw [DecayScale.Near,← mul_sub]
    convert hc using 2
    dsimp only [k]
    simp only [sub_mul,mul_sub]
    abel

end StrongAdditivity.Regulation.Samples
