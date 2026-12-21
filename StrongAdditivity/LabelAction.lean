import StrongAdditivity.LabelOperator
import StrongAdditivity.GainMap

/-! # The module identity for coefficients supported on fixed labels -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E A F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]

def act (N : I → CMatrix A) (Y : I → Matrix A F ℂ) (i : I) := N i * Y i
def revAct (W : I → CMatrix F) (Y : I → Matrix A F ℂ) (i : I) := Y i * (W i)ᴴ

omit [Fintype I] [DecidableEq I] [DecidableEq A] [Fintype F] [DecidableEq F] in
theorem adj_act (N : I → CMatrix A) (Y : I → Matrix A F ℂ) :
    adjBlocks (act N Y) = revAct N (adjBlocks Y) := by
  funext i
  exact Matrix.conjTranspose_mul _ _

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [DecidableEq F] in
theorem adj_revAct (W : I → CMatrix F) (Y : I → Matrix A F ℂ) :
    adjBlocks (revAct W Y) = act W (adjBlocks Y) := by
  funext i
  rw [adjBlocks,revAct,conjTranspose_mul,conjTranspose_conjTranspose]
  rfl

def Respects (K : I → Matrix B E ℂ) (N : I → CMatrix A) (M : B → CMatrix A) : Prop :=
  ∀ i b e, K i b e ≠ 0 → M b = N i

variable {K : I → Matrix B E ℂ} {N : I → CMatrix A} {M : B → CMatrix A}

omit [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype A] [DecidableEq A] in
theorem Respects.adj (h : Respects K N M) : Respects K (adjBlocks N) (adjBlocks M) :=
  fun i b e he => congrArg Matrix.conjTranspose (h i b e he)

omit [DecidableEq I] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem Respects.combine_act (h : Respects K N M) (Y : I → Matrix A F ℂ) :
    combine K (act N Y) = labelOp M * combine K Y := by
  rw [combine_tensor,combine_tensor,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext ⟨b,x⟩ ⟨e,y⟩
  rw [labelOp_apply]
  by_cases he : K i b e = 0
  · simp [he]
  · simp [act,h i b e he,Matrix.mul_apply,Finset.mul_sum,mul_left_comm]

omit [DecidableEq I] [DecidableEq A] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem Respects.combine_adjAct (h : Respects K N M) (Y : I → Matrix A F ℂ) :
    combine K (act (adjBlocks N) Y) = (labelOp M)ᴴ * combine K Y := by
  rw [h.adj.combine_act,labelOp_adj]
  rfl

end StrongAdditivity
