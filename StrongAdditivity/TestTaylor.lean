import StrongAdditivity.GramControl
import StrongAdditivity.BlockDerivative
import StrongAdditivity.ShearTaylor

/-! # Uniform quadratic Taylor estimate for the two conjugated logarithms -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind}

def testLog (m : LinkKind) (Y : I → CMatrix A) (i k : I) (c r : ℝ) :=
  let Z := logLeft (testMap m i k c r Y)
  match m with
  | .row => twist (jump A) r Z
  | .col => Z

def firstLog (m : LinkKind) (F : CMatrix (Bool × A)) :=
  let D := logDifferential (F*Fᴴ) (linGram m F)
  match m with
  | .row => D + (logLeft F * jump A - jump A * logLeft F)
  | .col => D

theorem base_log (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) :
    logLeft (baseFactor Y i k c) =
      labelOp (fun b => cfc Real.log (baseGram Y i k c b)) := by
  rw [logLeft,base_square,label_cfc (fun b => (base_pos h i k c b).isHermitian)]

theorem test_taylor (h : ∀ i, IsUnit (Y i)) (hh : Controlled m Y i k c L)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 8*L*r ≤ 1) :
    let F := baseFactor Y i k c
    ‖testLog m Y i k c r - logLeft F - r • firstLog m F‖ ≤ 40*(2*L)^2*r^2 := by
  let F := baseFactor Y i k c
  have hx : (F*Fᴴ).PosDef := by
    unfold F
    rw [base_square]
    exact label_posDef (base_pos h i k c)
  have hr' := hr.2.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
  have hc : 1 ≤ 2*L := by linarith [hh.one]
  have ht := taylor_quadratic hx (gram_positive (test_unit h m i k c r))
    hh.gram.1 hh.gram.2 hc hr.1 hr' (by linarith) (gram_path Y i k c m hr)
  cases m
  · have he : jump A * logLeft F * jump A = 0 := by
      unfold F
      rw [base_log h,jump_diag_jump]
    exact twist_taylor jump_norm hr.1 hr' hc he (differential_norm hx hh.gram.1) ht
  · exact ht.trans (by gcongr; norm_num)

theorem off_taylor (h : ∀ i, IsUnit (Y i)) (hh : Controlled m Y i k c L)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 8*L*r ≤ 1) (b : Bool) :
    ‖tile b (!b) (testLog m Y i k c r) -
      r • tile b (!b) (firstLog m (baseFactor Y i k c))‖ ≤ 40*(2*L)^2*r^2 := by
  have hp := (tile_norm b (!b) _).trans (test_taylor h hh hr hs)
  rw [tile_sub,tile_sub,tile_smul,base_log h,tile_label,ite_eq_right (by cases b <;> decide),
    sub_zero] at hp
  exact hp

end StrongAdditivity.IntegralProbe
