import StrongAdditivity.ProperAlternating
import StrongAdditivity.QutritSkewRank
import StrongAdditivity.RankMaxima

/-! # The full family of diagonally scaled alternating spaces -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Qutrit

def alternatingFrame (d : Tri → ℝ) : (Tri → ℂ) →ₗ[ℂ] (Tri × Tri → ℂ) where
  toFun z := fun p => (realDiag d * RankSpace.alternatingMap z) p.1 p.2
  map_add' x y := by
    funext p
    rw [map_add,Matrix.mul_add]
    rfl
  map_smul' c x := by
    funext p
    rw [map_smul,Matrix.mul_smul]
    rfl

def scaledSpace (d : Tri → ℝ) := (alternatingFrame d).range

theorem mem_scaledSpace (d : Tri → ℝ) (v : Tri × Tri → ℂ) :
    v ∈ scaledSpace d ↔ ∃ H : CMatrix Tri, Hᵀ = -H ∧ coeff v = realDiag d * H := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,RankSpace.skew_transpose (-(z 2)) (z 0) (z 1),rfl⟩
  · rintro ⟨H,hh,he⟩
    obtain ⟨z,rfl⟩ := RankSpace.alternating_onto H hh
    refine ⟨z,?_⟩
    funext p
    exact congrArg (fun M => M p.1 p.2) he.symm

variable {d : Tri → ℝ}

theorem alternatingFrame_injective (hd : ∀ i, 0 < d i) :
    Function.Injective (alternatingFrame d) := by
  intro x y h
  have he (i j : Tri) : RankSpace.alternatingMap x i j = RankSpace.alternatingMap y i j := by
    have hh : (realDiag d * RankSpace.alternatingMap x) i j =
        (realDiag d * RankSpace.alternatingMap y) i j := congrFun h (i,j)
    rw [realDiag,Matrix.diagonal_mul,Matrix.diagonal_mul] at hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne') hh
  funext i
  fin_cases i
  · exact he 1 2
  · exact he 2 0
  · simpa [RankSpace.alternatingMap,RankSpace.skew] using he 0 1

theorem scaledSpace_dim (hd : ∀ i, 0 < d i) : Module.finrank ℂ (scaledSpace d) = 3 := by
  rw [scaledSpace,LinearMap.finrank_range_of_inj (alternatingFrame_injective hd),
    Module.finrank_pi,Fintype.card_fin]

theorem scaledSpace_constant (hd : ∀ i, 0 < d i) (v : Tri × Tri → ℂ)
    (hv : v ∈ scaledSpace d) (hn : v ≠ 0) : schmidtRank v = 2 := by
  obtain ⟨H,hh,he⟩ := (mem_scaledSpace d v).mp hv
  exact scaled_alternating_rank d hd hn H hh he

theorem scaledSpace_upper (hd : ∀ i, 0 < d i) : upperRank (scaledSpace d) = 2 := by
  have hn : scaledSpace d ≠ ⊥ := by
    intro h
    have he := scaledSpace_dim hd
    rw [h,finrank_bot] at he
    contradiction
  obtain ⟨v,hv,hz,he⟩ := upperRank_attained _ hn
  exact he.symm.trans (scaledSpace_constant hd v hv hz)

end Qutrit

end StrongAdditivity
