import StrongAdditivity.ProbeSampling
import StrongAdditivity.UniformTransport

/-! # Recovering compatible actions along arbitrary choices of dimensions and scales -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {c a r δ b : ℝ} {d q j : ℕ}

abbrev Selection (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ) (d : ℕ) :=
  (j : ℕ) → Slice o K C c d j

namespace Selection
variable [Nonempty I] (x : Selection o K C c d)

def samples : u.Samples K C := fun j => (x j).sample
def initial : x.samples.Tuples := fun j => (x j).s.initial
def N : x.samples.Operators := fun i j => (x j).s.N i
def W : x.samples.Operators := fun i j => (x j).s.W i

theorem rapid {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ tolerance (x j).r j) :
    x.samples.scale.Fast f :=
  x.samples.fast_power.of_bound (Eventually.of_forall fun j => (hf j).trans (x j).bracket.error)

theorem poly {X : SeqMat x.samples.Sizes} (hx : ∀ j, ‖X j‖ ≤ ((x j).r^d)⁻¹) :
    x.samples.scale.Poly X := by
  refine ⟨d,Eventually.of_forall fun j => ?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hx j).trans (inv_anti₀ (pow_pos (x.samples.scale.pos j) _)
    (pow_le_pow_left₀ (x.samples.scale.pos j).le (x j).bracket.invert d))

theorem actions : x.samples.LinkActions x.N x.W where
  row i := funext fun j => (x j).data.row i
  col i := funext fun j => (x j).data.col i
  left i := x.poly fun j => (x j).data.left i
  right i := x.poly fun j => (x j).data.right i
  relative i := x.poly fun j => (x j).data.relative i
  agree i := by
    apply x.rapid
    intro j
    rw [abs_of_nonneg (HS_nonneg _)]
    exact (x j).data.agree i

theorem flow (j : ℕ) (m : LinkKind) (i : I) (t : ℝ) :
    x.samples.transportAt m i j (fun e => x.N e j) t =
      HS (((x j).s.N (neighbor u m i) * (x j).s.flow u m i t -
        (x j).s.flow u m i t * (x j).s.N i) * CFC.sqrt (rowG (x j).s.Y i)) := by
  cases m <;> rfl

end Selection

end StrongAdditivity.IntegralProbe
