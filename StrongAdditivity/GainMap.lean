import StrongAdditivity.RowLink
import StrongAdditivity.GainBound

/-! # Orthogonal block maps of different output sizes in one finite sum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] {K : I → Matrix B E ℂ} {q : I → ℝ}

omit [DecidableEq B] [DecidableEq E] in
theorem OrthogonalMap.adj (hk : OrthogonalMap K q) : OrthogonalMap (adjBlocks K) q := by
  intro i j
  rw [adjBlocks,adjBlocks,hsInner_adj,hk]
  by_cases hij : j = i
  · subst j; rfl
  · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij)]

structure GainMap (I : Type) [DecidableEq I] where
  B : Type
  E : Type
  [fb : Fintype B]
  [db : DecidableEq B]
  [fe : Fintype E]
  [de : DecidableEq E]
  K : I → Matrix B E ℂ
  q : I → ℝ
  orthogonal : OrthogonalMap K q
  bounded : ∀ i, q i ≤ 1

attribute [instance] GainMap.fb GainMap.db GainMap.fe GainMap.de

namespace GainMap

def full (K : I → Matrix B E ℂ) (hk : OrthogonalMap K (fun _ => 1)) : GainMap I :=
  ⟨B,E,K,fun _ => 1,hk,fun _ => le_rfl⟩

def pair {i j : I} (h : i ≠ j) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : GainMap I :=
  ⟨Unit,Bool,rowLink i j t,linkWeights i j t,rowLink_orthogonal i j ht,linkWeights_le h ht'⟩

def adj (S : GainMap I) : GainMap I :=
  ⟨S.E,S.B,adjBlocks S.K,S.q,S.orthogonal.adj,S.bounded⟩

variable [Fintype I] (S : GainMap I)

def value (Y : I → Matrix D F ℂ) := blockGain S.K S.q Y

def vel (Y Z : I → Matrix D F ℂ) := gainVelocity S.K Y Z

def factor := holderFactor I S.B

theorem factor_nonneg : 0 ≤ S.factor := holderFactor_nonneg I S.B

theorem value_adj (Y : I → Matrix D F ℂ) : S.adj.value Y = S.value (adjBlocks Y) := by
  change blockGain (adjBlocks S.K) S.q Y = blockGain S.K S.q (adjBlocks Y)
  have he := combine_adj S.K (adjBlocks Y)
  rw [adjBlocks_adj] at he
  rw [blockGain,he,G_adj,blockGain]
  simp only [adjBlocks,G_adj]

omit [DecidableEq F] in
theorem value_full (hk : OrthogonalMap K (fun _ => 1)) (Y : I → Matrix D F ℂ) :
    (full K hk).value Y = G (combine K Y) - ∑ i, G (Y i) := by
  change blockGain K (fun _ => 1) Y = _
  simp only [blockGain,one_mul]

omit [DecidableEq F] in
theorem vel_bound [Nonempty I] [Nonempty D] (Y Z : I → Matrix D F ℂ) :
    |S.vel Y Z| ≤ 2 * (S.factor * √(tupleMass Y+1) * √(tupleMass Z)) :=
  gainVelocity_bound S.orthogonal S.bounded _ _

theorem taylor [Nonempty I] [Nonempty D] (Y Z : I → Matrix D F ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) :
    |S.value (stepBlocks Y Z t) - S.value Y - t * S.vel Y Z| ≤
      t * (2 * (S.factor * √(tupleMass Y+tupleMass Z+1) * √t * √(tupleMass Z))) :=
  blockGain_taylor S.orthogonal S.bounded Y Z ht ht'

end GainMap
end StrongAdditivity
