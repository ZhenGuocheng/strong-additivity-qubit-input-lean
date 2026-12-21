import StrongAdditivity.ControlledAction
import StrongAdditivity.WeightedProducts

/-! # Passing a weighted commutator through a product -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {H M N L : SeqMat A}

namespace DecayScale

theorem WComm.mul (h : s.WComm H M L) (g : s.WComm H N L)
    (hm : s.Poly M) (hn : s.Controlled H N) (hl : s.Poly L) :
    s.WComm H (M*N) L := by
  have ht := weighted_factor (hm.mul hl) (hl.mul hm) hn.poly hn.root h
  rw [WComm,mul_assoc M N L,← mul_assoc L M N]
  refine Near.trans ?_ ht
  rw [mul_assoc M (N*L),mul_assoc M L N,mul_assoc M (L*N)]
  exact Near.left g hm

end DecayScale
end StrongAdditivity
