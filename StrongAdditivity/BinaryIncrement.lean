import StrongAdditivity.EnvelopePrice
import StrongAdditivity.EnvelopeSeparation

/-! # Unconditional two-column estimate with a positive semidefinite auxiliary matrix -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Binary Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


theorem binary_envelope (X : Matrix (Bit × A) (Bit × B) ℂ)
    {V : Side A} (hv : V.PosSemidef) :
    g (X * Xᴴ + V) - (localSum X + g V) ≤ envelope 0 (cellMass X,diagMass V) := by
  by_contra! hn
  have h0 : 0 ≤ ((cellMass X,diagMass V) : Data) := ⟨cellMass_nn X,diagMass_nn hv⟩
  obtain ⟨l,hl,h⟩ := separate_upper h0 hn
  have he := binary_bound (priced h) X hv
  rw [as_charge] at he
  exact hl.not_ge he

theorem binary_increment (X : Matrix (Bit × A) (Bit × B) ℂ)
    {V : Side A} (hv : V.PosSemidef) :
    g (X * Xᴴ + V) - g V + (cells (cellMass X) - localSum X) ≤
      optimum (gram (cellMass X)) (diagMass V) := by
  have he := binary_envelope X hv
  simp only [envelope,visible_zero] at he
  linarith

theorem binary_stationary (X : Matrix (Bit × A) (Bit × B) ℂ)
    {V : Side A} (hv : V.PosSemidef)
    (hm : 0 < massQ (gram (cellMass X))) (ha : good (diagMass V))
    {t : ℝ} (ht : t ∈ Ioo 0 (cap (diagMass V))) (hg : gap (gram (cellMass X)) (diagMass V) t = 0) :
    g (X * Xᴴ + V) - g V + (cells (cellMass X) - localSum X) ≤
      entropySum (aux (diagMass V) t + gram (cellMass X)) - entropySum (aux (diagMass V) t) :=
  (binary_increment X hv).trans_eq
    (optimum_stationary (gram_cone (cellMass_nn _)) hm (gram_off _) ha ht hg)

theorem binary_initial (X : Matrix (Bit × A) (Bit × B) ℂ) :
    g (X * Xᴴ) + (cells (cellMass X) - localSum X) ≤ entropySum (gram (cellMass X)) := by
  have h := binary_increment X (show (0 : Side A).PosSemidef from PosSemidef.zero)
  obtain ⟨t,ht,he⟩ := optimum_attained (gram (cellMass X)) (diagMass (0 : Side A))
  rw [he,add_zero,g_zero,sub_zero] at h
  have hz : diagMass (0 : Side A) = 0 := by ext; simp [diagMass]
  rw [hz,cap] at ht
  have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
  rw [surplus,hz,ht0,show aux 0 0 = 0 by simp [aux],zero_add] at h
  simpa [entropySum,hi,lo,rad,off,diff,massQ] using h

end StrongAdditivity.Bloch
