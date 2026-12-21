import StrongAdditivity.RootWeight
import StrongAdditivity.PushCommutation

/-! # Replacing factors in weighted products -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H M N P : SeqMat A}

theorem weighted_factor (hp : s.Poly P) (hm : s.Poly M) (hn : s.Poly N)
    (hc : s.Near (H * N) (N * H)) (he : s.Near (P * H) (M * H)) :
    s.Near (P * N * H) (M * N * H) := by
  rw [mul_assoc,mul_assoc]
  refine (hc.symm.left hp).trans (DecayScale.Near.trans ?_ (hc.left hm))
  rw [← mul_assoc,← mul_assoc]
  exact he.right hn

theorem adjoint_factor (h₁ : s.Near (P * X) (M * X))
    (h₂ : s.Near (seqAdj P * X) (seqAdj M * X))
    (hc : s.Near (rootSeq X * P) (P * rootSeq X)) :
    s.Near (rootSeq X * M) (M * rootSeq X) := by
  have he := (near_root_iff.mpr h₂).adj
  rw [seqAdj_mul,seqAdj_mul,seqAdj_adj,rootSeq_adj,seqAdj_adj] at he
  exact he.symm.trans (hc.trans (near_root_iff.mpr h₁))

theorem Bridge.push_left_near (f : Bridge s X Y) (hu : UnitarySeq f.toWire.L)
    {T : Wire s X X} (he : s.Near (T.L * X) (M * X)) :
    s.Near ((f.push T).L * Y) (f.toWire.L * M * seqAdj f.toWire.L * Y) := by
  rw [f.push_unitary hu,← f.back_L hu,mul_assoc,mul_assoc _ f.back.L,f.back.map,
    ← mul_assoc,← mul_assoc, mul_assoc f.toWire.L T.L,mul_assoc f.toWire.L M]
  exact (he.left f.toWire.left).right f.back.right

end StrongAdditivity
