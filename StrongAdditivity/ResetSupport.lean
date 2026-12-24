import StrongAdditivity.Support

/-! # Decomposing the image in the distinguished row and column -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Reset
open scoped MatrixOrder ComplexOrder

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {b : PureVector B} {e : PureVector E}
    {V : Matrix (B × E) A ℂ} {L : Matrix B A ℂ} {U : Matrix E A ℂ}

/-- The image lies in the sum of the two tensor subspaces. -/
def InCross (V : Matrix (B × E) A ℂ) (b : PureVector B) (e : PureVector E) :=
  ∀ x, ∃ (m : B → ℂ) (s : E → ℂ), ∀ i j,
    (V *ᵥ x) (i,j) = b.amp i * s j + m i * e.amp j

/-- The contraction obtained by pairing the environment with the distinguished vector. -/
def extract (V : Matrix (B × E) A ℂ) (e : PureVector E) : Matrix B A ℂ :=
  Matrix.of fun i k => ∑ j, star (e.amp j) * V (i,j) k

structure Split (V : Matrix (B × E) A ℂ) (b : PureVector B) (e : PureVector E)
    (L : Matrix B A ℂ) (U : Matrix E A ℂ) : Prop where
  entry : ∀ i j k, V (i,j) k = L i k * e.amp j + b.amp i * U j k
  orth : ∀ k, ∑ j, star (e.amp j) * U j k = 0

theorem InCross.split (h : InCross V b e) : ∃ U, Split V b e (extract V e) U := by
  have hc (k : A) : ∃ (m : B → ℂ) (s : E → ℂ), ∀ i j,
      V (i,j) k = b.amp i * s j + m i * e.amp j := by
    obtain ⟨m,s,he⟩ := h (Pi.single k 1)
    rw [Matrix.mulVec_single_one] at he
    exact ⟨m,s,he⟩
  choose m s hc using hc
  let t (k : A) := ∑ j, star (e.amp j) * s k j
  have he : ∑ j, star (e.amp j) * e.amp j = 1 := ket_norm e
  have hx (i : B) (k : A) : extract V e i k = b.amp i * t k + m k i := by
    calc
      _ = b.amp i * t k + m k i * (∑ j, star (e.amp j) * e.amp j) := by
        simp only [extract,Matrix.of_apply,hc,t,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [he,mul_one]
  refine ⟨Matrix.of fun j k => s k j - e.amp j * t k,?_,?_⟩
  · intro i j k
    rw [Matrix.of_apply,hx,hc]
    ring
  · intro k
    simp only [Matrix.of_apply,mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,he,
      one_mul,t,sub_self]

omit [DecidableEq A] in
theorem Split.support (h : Split V b e L U) : InCross V b e := by
  intro x
  refine ⟨L *ᵥ x,U *ᵥ x,fun i j => ?_⟩
  simp only [Matrix.mulVec,dotProduct,h.entry,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Reset

end StrongAdditivity
