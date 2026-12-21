import StrongAdditivity.SequenceNorm

/-! # Calculus of rapidly vanishing errors -/

noncomputable section
namespace StrongAdditivity.DecayScale
open Matrix QIT Filter Topology
open scoped Matrix.Norms.L2Operator

variable {A : ℕ → Type} [∀ j, Fintype (A j)] {s : DecayScale} {X Y Z V : SeqMat A}

@[refl] theorem Near.refl (s : DecayScale) (X : SeqMat A) : s.Near X X := by
  rw [Near,sub_self]
  exact Tiny.zero _

theorem Near.of_eq (s : DecayScale) (h : X = Y) : s.Near X Y := h ▸ Near.refl s X

@[symm] theorem Near.symm (h : s.Near X Y) : s.Near Y X := by
  unfold Near Tiny at h ⊢
  simpa only [Pi.sub_apply,HS_sub_comm (Y _) (X _)] using h

theorem Near.trans (h : s.Near X Y) (g : s.Near Y Z) : s.Near X Z := by
  rw [Near,← sub_add_sub_cancel X Y Z]
  exact Tiny.add h g

instance : Trans (@Near A _ s) (@Near A _ s) (@Near A _ s) where
  trans := Near.trans

theorem Near.adj (h : s.Near X Y) : s.Near (seqAdj X) (seqAdj Y) := by
  rw [Near,← seqAdj_sub]
  exact Tiny.adj h

theorem Near.add (h : s.Near X Y) (g : s.Near Z V) : s.Near (X+Z) (Y+V) := by
  rw [Near,show X+Z-(Y+V) = X-Y+(Z-V) by abel]
  exact Tiny.add h g

theorem Near.sub (h : s.Near X Y) (g : s.Near Z V) : s.Near (X-Z) (Y-V) := by
  rw [Near,show X-Z-(Y-V) = X-Y-(Z-V) by abel]
  exact Tiny.sub h g

variable [∀ j, DecidableEq (A j)]

theorem Near.left (h : s.Near X Y) (g : s.Poly Z) : s.Near (Z * X) (Z * Y) := by
  rw [Near,← mul_sub]
  exact Tiny.left h g

theorem Near.right (h : s.Near X Y) (g : s.Poly Z) : s.Near (X * Z) (Y * Z) := by
  rw [Near,← sub_mul]
  exact Tiny.right h g

theorem Near.mul (h : s.Near X Y) (g : s.Near Z V) (hy : s.Poly Y) (hz : s.Poly Z) :
    s.Near (X * Z) (Y * V) := (h.right hz).trans (g.left hy)

end StrongAdditivity.DecayScale
