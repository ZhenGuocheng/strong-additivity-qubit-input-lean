import StrongAdditivity.ExactClassification

/-! # Using both unitary alternatives of Lemma S2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  {K : Submodule ℂ (B × E → ℂ)}

omit [Fintype B] [Fintype E] in
theorem corner_expansion (N : Matrix B E ℂ) (a : B) (b : E)
    (hn : ∀ i j, i ≠ a → j ≠ b → N i j = 0) :
    ∃ (m : B → ℂ) (s : E → ℂ),
      N = vecMulVec (Pi.single a 1) s + vecMulVec m (Pi.single b 1) := by
  refine ⟨fun i => if i = a then 0 else N i b,N a,?_⟩
  ext i j
  rw [Matrix.add_apply,vecMulVec_apply,vecMulVec_apply]
  by_cases hi : i = a
  · subst i
    simp
  by_cases hj : j = b
  · subst j
    simp [hi]
  simp [hi,hj,hn i j hi hj]

theorem UnitaryCross.cross (h : UnitaryCross K) : Cross (supportMatrix K) := by
  obtain ⟨L,R,a,b,h⟩ := h
  refine ⟨star (L : CMatrix B) *ᵥ Pi.single a 1,
    star (R : CMatrix E) *ᵥ Pi.single b 1,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨m,s,he⟩ := corner_expansion _ a b (h v hv)
  refine ⟨star (L : CMatrix B) *ᵥ m,star (R : CMatrix E) *ᵥ s,?_⟩
  have hm := congrArg (fun N => star (L : CMatrix B) * N * (star (R : CMatrix E))ᵀ) he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.transpose_mul,Unitary.coe_star_mul_self,Matrix.transpose_one,
    Matrix.mul_one] at hm
  rw [Matrix.mul_add, Matrix.add_mul,mul_vecMulVec,mul_vecMulVec,vecMulVec_mul,vecMulVec_mul,
    vecMul_transpose,vecMul_transpose] at hm
  exact fun i j => congrArg (fun M : Matrix B E ℂ => M i j) hm

theorem FullScaledSkew.scaled (h : FullScaledSkew K) : ScaledSkew (supportMatrix K) := by
  obtain ⟨_,_,L,R,d,_,_,hd,he⟩ := h
  exact ⟨L,R,d,hd,fun x => (he _).mp ⟨x,rfl⟩⟩

end StrongAdditivity
