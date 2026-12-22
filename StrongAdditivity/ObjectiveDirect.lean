import StrongAdditivity.ProbeDirect
import StrongAdditivity.IntegralSupremum

/-! # The scalar maximum bounds the continuous objective on a diagonal tuple -/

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

omit [DecidableEq E] in
theorem direct_objective (o : Ordering u) (K : I → Matrix B E ℂ) (C : CMatrix I)
    (z : A → I → ℂ) :
    objective o K C (diagonalTuple z) = ∑ j, objective o K C (oneEntry (z j)) := by
  rw [objective,J₀_diagonal,direct_penalty,direct_pair]
  have he (x : I → ℂ) : J₀ K C (oneEntry x) = Jscalar K C x := by
    rw [oneEntry,J₀_diagonal,Fintype.sum_unique]
  simp only [objective,he,Finset.sum_add_distrib,← Finset.mul_sum]

omit [DecidableEq I] in
theorem one_mass (z : I → ℂ) : tupleMass (oneEntry z) = StrongAdditivity.mass z := by
  rw [oneEntry,tupleMass_diagonal,Fintype.sum_unique]

omit [DecidableEq E] in
theorem scalar_upper [Nonempty I] (o : Ordering u)
    (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian) (z : I → ℂ) :
    objective o K C (oneEntry z) ≤ fixedScore o K C 1 * StrongAdditivity.mass z := by
  let Y := blocks (basisKet (Classical.arbitrary I,(0:Fin 1),(0:Fin 1)))
  have hy : tupleMass Y = 1 := blocks_unit _
  obtain ⟨Z,hz,_⟩ := attain_unit o hk hc hy
  have hh := hz.best (diagonalTuple (fun _ : Fin 1 => z))
  rwa [direct_objective,Fintype.sum_unique,tupleMass_diagonal,Fintype.sum_unique,← hz.fixed] at hh

omit [DecidableEq E] in
theorem direct_upper [Nonempty I] (o : Ordering u)
    (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian) (z : A → I → ℂ) :
    objective o K C (diagonalTuple z) ≤ fixedScore o K C 1 * tupleMass (diagonalTuple z) := by
  rw [direct_objective,tupleMass_diagonal,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => scalar_upper o hk hc _

theorem scalar_le_best [Nonempty I] (o : Ordering u)
    (hk : OrthogonalMap K (fun _ => 1)) (hc : C.IsHermitian) :
    fixedScore o K C 1 ≤ bestScore o K C := by
  let Y := blocks (basisKet (Classical.arbitrary I,(0:Fin 1),(0:Fin 1)))
  have hy : tupleMass Y = 1 := blocks_unit _
  obtain ⟨Z,hz,_⟩ := attain_unit o hk hc hy
  rw [hz.fixed]
  exact best_unit o hk C hz.unit

end StrongAdditivity.IntegralProbe
