import StrongAdditivity.NearSequence

/-! # Linear combinations and products of actions commuting with a weight -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {H M N L : SeqMat A}

namespace DecayScale

open scoped Matrix.Norms.L2Operator

theorem Poly.smul (hm : s.Poly M) (c : ℂ) : s.Poly (c • M) := by
  simpa only [Poly,Pi.smul_apply,norm_smul] using (Moderate.const s ‖c‖).mul hm

omit [∀ j, DecidableEq (A j)] in
theorem Near.smul (h : s.Near M N) (c : ℂ) : s.Near (c • M) (c • N) := by
  rw [Near,← smul_sub]
  simpa only [Tiny,Pi.smul_apply,HS_smul_complex] using (Moderate.const s ‖c‖).mul_fast h

structure Controlled (s : DecayScale) (H M : SeqMat A) : Prop where
  poly : s.Poly M
  root : s.Near (H * M) (M * H)

namespace Controlled

theorem one (s : DecayScale) (H : SeqMat A) : s.Controlled H 1 :=
  ⟨.one _,by rw [mul_one,one_mul]⟩

theorem mul (hm : s.Controlled H M) (hn : s.Controlled H N) :
    s.Controlled H (M*N) := by
  refine ⟨hm.poly.mul hn.poly,?_⟩
  rw [← mul_assoc,mul_assoc M N H]
  refine (hm.root.right hn.poly).trans ?_
  rw [mul_assoc]
  exact hn.root.left hm.poly

theorem add (hm : s.Controlled H M) (hn : s.Controlled H N) :
    s.Controlled H (M+N) :=
  ⟨hm.poly.add hn.poly,by rw [mul_add,add_mul]; exact hm.root.add hn.root⟩

theorem smul (hm : s.Controlled H M) (c : ℂ) : s.Controlled H (c • M) :=
  ⟨hm.poly.smul c,by rw [mul_smul_comm,smul_mul_assoc]; exact hm.root.smul c⟩

end Controlled

def WComm (s : DecayScale) (H M N : SeqMat A) : Prop := s.Near (M*N*H) (N*M*H)

namespace WComm

omit [∀ j, DecidableEq (A j)] in
theorem symm (h : s.WComm H M N) : s.WComm H N M := Near.symm h

theorem one (s : DecayScale) (H M : SeqMat A) : s.WComm H 1 M := by
  rw [WComm,mul_one,one_mul]

theorem add (h : s.WComm H M L) (g : s.WComm H N L) : s.WComm H (M+N) L := by
  simp only [WComm,mul_add,add_mul]
  exact Near.add h g

theorem smul (h : s.WComm H M L) (c : ℂ) : s.WComm H (c • M) L := by
  simp only [WComm,mul_smul_comm,smul_mul_assoc]
  exact Near.smul h c

end WComm
end DecayScale
end StrongAdditivity
