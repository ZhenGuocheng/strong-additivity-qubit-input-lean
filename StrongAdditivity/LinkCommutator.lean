import StrongAdditivity.PairLog
import StrongAdditivity.LinkControl
import StrongAdditivity.ComparisonErrors

/-! # A small residual forces commutation with a difference of logarithms -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {i k : I} {Y N : I → CMatrix A} {t : ℝ}

def commMat (L N : CMatrix A) : CMatrix A := L * N - N * L

theorem linkBlock_comm (h : i ≠ k) (hn : N k = N i) (T : I → CMatrix A)
    (b : Bool) (ht : 0 < t)
    (hl : ∀ Z : CMatrix A,
      HS ((linkLog Y i k - logLeft (Y (if b then k else i))) * Z) ≤ t⁻¹ * HS Z) :
    HS (commMat (linkLog Y i k - logLeft (Y (if b then k else i))) (N i) *
      Y (if b then k else i)) ≤
      HS ((plainPair h).jump Y (act N Y) T) + t⁻¹ * √(tupleMass (act N Y - T)) := by
  let l := if b then k else i
  let L := linkLog Y i k - logLeft (Y l)
  have he : N l = N i := by dsimp only [l]; split <;> simp [hn]
  have hh : commMat L (N i) * Y l =
      linkBlock b ((plainPair h).jump Y (act N Y) T) + L * (act N Y - T) l := by
    change _ = (linkBlock b ((plainPair h).leftLog Y T) -
      linkBlock b ((plainPair h).rightLog Y (act N Y))) + _
    rw [linkBlock_leftLog,linkBlock_rightLog h Y hn]
    change commMat L (N i) * Y l = L * T l - N i * (L * Y l) + L * (act N Y - T) l
    rw [Pi.sub_apply,act,he,Matrix.mul_sub,commMat,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc]
    abel
  change HS (commMat L (N i) * Y l) ≤ _
  rw [hh]
  exact (HS_add _ _).trans (add_le_add (HS_linkBlock _ _)
    ((hl _).trans (mul_le_mul_of_nonneg_left (HS_le_mass _ l) (inv_nonneg.mpr ht.le))))

theorem link_comm (h : i ≠ k) (hn : N k = N i) (T : I → CMatrix A)
    (ht : 0 < t) (hi : (rowG Y i).PosDef) (hk : (rowG Y k).PosDef)
    (h₁ : t • rowG Y k ≤ rowG Y i) (h₂ : t • rowG Y i ≤ rowG Y k) :
    HS (commMat (logLeft (Y i) - logLeft (Y k)) (N i) * Y i) ≤
      (√(t⁻¹) + 1) * (HS ((plainPair h).jump Y (act N Y) T) +
        t⁻¹ * √(tupleMass (act N Y - T))) := by
  have h₃ := linkBlock_comm h hn T false ht (Y := Y)
    (link_log_bound hi (rowG_pos Y k) ht h₁)
  have h₄ := linkBlock_comm h hn T true ht (Y := Y) (by
    rw [linkLog,add_comm]
    exact link_log_bound hk (rowG_pos Y i) ht h₂)
  let L := linkLog Y i k
  have he : commMat (logLeft (Y i) - logLeft (Y k)) (N i) =
      commMat (L - logLeft (Y k)) (N i) - commMat (L - logLeft (Y i)) (N i) := by
    simp only [commMat,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he,Matrix.sub_mul,add_mul,one_mul]
  exact (HS_sub _ _).trans (add_le_add ((gram_transfer ht h₂ _).trans
    (mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg _))) h₃)

end StrongAdditivity
