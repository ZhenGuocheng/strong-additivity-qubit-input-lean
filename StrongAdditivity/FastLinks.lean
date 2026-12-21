import StrongAdditivity.LinkCommutator
import StrongAdditivity.ProbeJump

/-! # Extracting the commutator on any fixed link of a family of samples -/

noncomputable section
namespace StrongAdditivity.Regulation
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [Fintype I] in
theorem sideMap_zero (u : Regulation I) (m : Matching I) (i : I) :
    u.sideMap m 0 i = plainPair (m.ne i).symm := by
  simp only [sideMap,plainPair,pow_zero]

namespace Samples

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

omit [DecidableEq E] in
theorem fast_link {Y N T : w.Tuples} (m : Matching I) (i : I)
    (hn : ∀ j, N j (m.mate i) = N j i)
    (hp : ∀ j k, (rowG (Y j) k).PosDef)
    (hc : ∀ j k, w.scale.x j • rowG (Y j) (m.mate k) ≤ rowG (Y j) k)
    (he : w.scale.Fast fun j => √(tupleMass (act (N j) (Y j) - T j)))
    (hd : w.scale.Fast fun j => HS ((u.sideMap m 0 i).jump (Y j) (act (N j) (Y j)) (T j))) :
    w.scale.Fast fun j =>
      HS (commMat (logLeft (Y j i) - logLeft (Y j (m.mate i))) (N j i) * Y j i) := by
  have hi := DecayScale.Moderate.inv_scale w.scale
  apply ((hi.sqrt.add (DecayScale.Moderate.const _ 1)).mul_fast
    (hd.add (hi.mul_fast he))).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _),sideMap_zero]
  have hk := hc j (m.mate i)
  rw [m.flip] at hk
  exact link_comm (m.ne i).symm (hn j) (T j) (w.scale.pos j) (hp j i)
    (hp j (m.mate i)) (hc j i) hk

end Samples
end StrongAdditivity.Regulation
