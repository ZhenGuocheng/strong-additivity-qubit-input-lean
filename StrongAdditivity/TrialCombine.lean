import StrongAdditivity.TrialZero
import StrongAdditivity.GainMap

/-! # Regrouping two copies under the coefficient maps -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def shuffleIso (e : D ≃ B) := ReferenceIsometry.ofInjective e e.injective

theorem shuffle_apply (e : D ≃ B) (f : F ≃ E) (V : Matrix D F ℂ) (i : D) (j : F) :
    ((shuffleIso e).matrix * V * (shuffleIso f).matrixᴴ) (e i) (f j) = V i j := by
  have he (a b : D) : (shuffleIso e).matrix (e a) b = if a = b then 1 else 0 := by
    simp [shuffleIso, ReferenceIsometry.ofInjective]
  have hf (a b : F) : (shuffleIso f).matrix (f a) b = if a = b then 1 else 0 := by
    simp [shuffleIso, ReferenceIsometry.ofInjective]
  simp [Matrix.mul_apply,he,hf]

omit [DecidableEq I] in
theorem G_combine_trial (K : I → Matrix B E ℂ) (Y Z : I → Matrix D F ℂ) (b h : ℝ) :
    G (combine K (trialTuple Y Z b h)) = G (twoCopy (combine K Y) (combine K Z) b h) := by
  let e := Equiv.prodSumDistrib B D D
  let f := Equiv.prodSumDistrib E F F
  rw [← G_isometries _ (shuffleIso e) (shuffleIso f)]
  apply congrArg G
  ext i j
  obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨y,v⟩,rfl⟩ := f.surjective j
  rw [shuffle_apply]
  cases u <;> cases v <;>
    simp [e,f,combine_tensor,trialTuple,twoCopy,Matrix.sum_apply,Finset.smul_sum,
      mul_left_comm]

end StrongAdditivity
