import StrongAdditivity.WeightedResidual
import StrongAdditivity.KernelError
import StrongAdditivity.IntegralResidual
import StrongAdditivity.FastAverage

/-! # Choosing one probe on each link and reflecting its shift variable -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples DecayScale Set
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty I]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ} {N W : w.Operators} {i k : I} {m : LinkKind}
    {b : Bool} {d : ℕ}

def picked (o : Ordering u) (m : LinkKind) (i : I) : Prop :=
  match m with
  | .row => i ∈ o.rows
  | .col => i ∈ o.cols

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem picked_or (o : Ordering u) (m : LinkKind) (i : I) :
    picked o m i ∨ picked o m (neighbor u m i) := by
  cases m
  · exact or_iff_not_imp_left.mpr (fun h => by
      change u.row.mate i ∈ o.rows
      by_contra hp
      exact h ((o.row i).mpr hp))
  · exact or_iff_not_imp_left.mpr (fun h => by
      change u.col.mate i ∈ o.cols
      by_contra hp
      exact h ((o.col i).mpr hp))

theorem window_orient {D : ℝ} (hd : 0 ≤ D) (b : Bool) (f : ℝ → ℝ) :
    windowInt D (fun c => f (signedShift b c)) = windowInt D f := by
  cases b
  · rfl
  have hh : -D ≤ D := by linarith
  change (∫ c in Ioc (-D) D, f (-c)) = ∫ c in Ioc (-D) D, f c
  rw [← intervalIntegral.integral_of_le hh,intervalIntegral.integral_comp_neg,neg_neg,
    intervalIntegral.integral_of_le hh]

def defectSeq (w : u.Samples K C) (N : w.Operators) (m : LinkKind) (i : I) (j : ℕ) :=
  rawSquare m (w j).Y (fun l => N l j) i (neighbor u m i)

def errorSeq (w : u.Samples K C) (N : w.Operators) (m : LinkKind) (i k : I) (j : ℕ) :=
  derivativeError m (w.block i j) (w.block k j) (N i j) (N k j)

theorem probe_integrals (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
    (hl : w.LinkActions N W) (hi : picked o m i) :
    (∀ j, FiniteIntegral (defectSeq w N m i j)) ∧
    w.scale.Fast (fun j => iterated (defectSeq w N m i j)) := by
  obtain ⟨hf,hr,hc⟩ := Maximizing.probe h ha hm hl i
  cases m
  · exact ⟨fun j => (hf j).1,hr hi⟩
  · exact ⟨fun j => (hf j).2,hc hi⟩

end StrongAdditivity.IntegralProbe
