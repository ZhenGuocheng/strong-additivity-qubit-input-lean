import StrongAdditivity.RowLink
import StrongAdditivity.EntropyProduct

/-! # Rewriting the mixing term as a block gain and a scalar quadratic cost -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype F]
    {t : ℝ}

theorem g_unit_tensor {X : CMatrix D} (h : X.IsHermitian) :
    g ((1 : CMatrix Unit) ⊗ₖ X) = g X := by
  have he : g (1 : CMatrix Unit) = 0 := by
    simpa [phi] using g_diagonal (fun _ : Unit => 1)
  rw [g_tensor Matrix.isHermitian_one h,he]
  simp

theorem rowLink_gain (i j : I) (ht : 0 ≤ t) (Y : I → Matrix D F ℂ) :
    mixGain (Y i * (Y i)ᴴ) (t • (Y j * (Y j)ᴴ)) =
      blockGain (rowLink i j t) (linkWeights i j t) Y - phi t * hsSq (Y j) := by
  have hi := posSemidef_self_mul_conjTranspose (Y i)
  have hj := posSemidef_self_mul_conjTranspose (Y j)
  have h : ∑ k, linkWeights i j t k * G (Y k) = G (Y i) + t * G (Y j) := by
    simp only [linkWeights, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mixGain,blockGain,h,G,rowLink_gram i j ht,g_unit_tensor
    (hi.add (hj.smul ht)).isHermitian,g_scale hj.isHermitian]
  unfold hsSq G
  ring

namespace Matching

omit [DecidableEq I] in
theorem sum_mate (m : Matching I) (f : I → ℝ) : (∑ i, f (m.mate i)) = ∑ i, f i :=
  Equiv.sum_comp (⟨m.mate,m.mate,m.flip,m.flip⟩ : Equiv.Perm I) f

omit [DecidableEq I] in
theorem sum_ordered (m : Matching I) {R : Type} (f : R → R → ℝ) (X : I → R) :
    m.sumPairs (fun a b => f a b + f b a) X = ∑ i, f (X i) (X (m.mate i)) := by
  have h := m.sum_mate (fun i => f (X i) (X (m.mate i)))
  simp only [m.flip] at h
  unfold sumPairs total
  rw [Finset.sum_add_distrib,h]
  ring

omit [DecidableEq I] in
theorem expand_ordered (m : Matching I) {R : Type} (N : ℕ) (w : ℕ → ℝ) (f : ℕ → R → R → ℝ)
    (X : I → R) :
    m.sumPairs (fun a b => ∑ k ∈ Finset.range N, w k * (f k a b + f k b a)) X =
      ∑ k ∈ Finset.range N, w k * ∑ i, f k (X i) (X (m.mate i)) := by
  simp_rw [← m.sum_ordered]
  unfold sumPairs total
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum,mul_div_assoc]

end Matching
end StrongAdditivity
