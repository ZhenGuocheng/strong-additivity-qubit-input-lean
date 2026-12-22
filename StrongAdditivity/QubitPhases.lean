import StrongAdditivity.QubitSpectrum
import StrongAdditivity.SpreadOrder
import StrongAdditivity.BlochScale
import StrongAdditivity.ScalarGrid

/-! # Phase alignment with a fixed auxiliary diagonal -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open QIT Matrix Binary
open scoped MatrixOrder ComplexOrder

def amplitude (B : Mat) := 2 * ‖(B * Bᴴ) 0 1‖

theorem weights_nn (L : Mat) : 0 ≤ weights L := fun _ => Complex.normSq_nonneg _

theorem row_norm (L : Mat) (i : Bit) : rows L i = weights L (i,0) + weights L (i,1) := by
  simp only [rows,weights,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Complex.star_def,Complex.mul_conj,Complex.add_re,Complex.ofReal_re]

theorem rows_nn (L : Mat) : 0 ≤ rows L := by
  intro i
  rw [row_norm]
  exact add_nonneg (weights_nn L _) (weights_nn L _)

theorem amplitude_in (B : Mat) : amplitude B ∈ Icc 0 (cap (rows B)) := by
  have he : aux (rows B) (amplitude B) = picture (B * Bᴴ) := rfl
  have h := cone_picture (posSemidef_self_mul_conjTranspose B)
  rw [cone,← he] at h
  have hn := pow_le_pow_left₀ (rad_nn _) h 2
  constructor
  · unfold amplitude
    positivity
  · apply le_of_sq_le_sq _ (cap_nn _)
    linarith only [hn,aux_gap (rows_nn B) (amplitude B)]

theorem amplitude_le (L : Mat) : amplitude L ≤ off (gram (weights L)) := by
  have he (i j : Bit) : √(weights L (i,j)) = ‖L i j‖ := by
    rw [weights,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  simp only [amplitude,gram,off,col,column,Prod.snd_add,Prod.fst_add,he]
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  have h := norm_add_le (L 0 0 * Lᴴ 0 1) (L 0 1 * Lᴴ 1 1)
  rw [norm_mul,norm_mul,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,norm_star,norm_star] at h
  rw [Matrix.conjTranspose_apply,Matrix.conjTranspose_apply]
  linarith only [h]

theorem aligned_data (L B : Mat) :
    let A := picture (L*Lᴴ+B*Bᴴ)
    let W := aux (rows B) (amplitude B) + gram (weights L)
    massQ A = massQ W ∧ diff A = diff W ∧ off A ≤ off W := by
  have hx (i : Bit) : ((L * Lᴴ) i i).re = weights L (i,0) + weights L (i,1) := row_norm _ _
  dsimp only
  constructor
  · simp only [massQ,picture,Matrix.add_apply,Complex.add_re,Prod.fst_add,aux,gram,
      col,column,rows,hx]
    ring
  constructor
  · simp only [diff,picture,Matrix.add_apply,Complex.add_re,Prod.snd_add,aux,gram,
      col,column,rows,hx]
    ring
  change 2*‖(L*Lᴴ) 0 1 + (B*Bᴴ) 0 1‖ ≤ amplitude B + off (gram (weights L))
  have h := amplitude_le L
  unfold amplitude at h ⊢
  linarith only [h,norm_add_le ((L*Lᴴ) 0 1) ((B*Bᴴ) 0 1)]

theorem phase_bound (L B : Mat) :
    g (L*Lᴴ+B*Bᴴ) ≤ entropySum (aux (rows B) (amplitude B) + gram (weights L)) := by
  obtain ⟨hm,hz,hx⟩ := aligned_data L B
  have ht := amplitude_in B
  rw [g_picture ((posSemidef_self_mul_conjTranspose L).add
    (posSemidef_self_mul_conjTranspose B)).isHermitian]
  apply spread_order hm _ ((aux_cone (rows_nn B) ht).add (gram_cone (weights_nn L)))
  apply le_of_sq_le_sq _ (rad_nn _)
  rw [rad_sq,rad_sq,hz]
  exact add_le_add_left (pow_le_pow_left₀ (by unfold off picture; positivity) hx 2) _

theorem scalar_envelope (L B : Mat) :
    g (L * Lᴴ + B * Bᴴ) - ((∑ i, phi (weights L i)) + G B) ≤
      envelope 0 (weights L,rows B) := by
  have he : G B = entropySum (aux (rows B) (amplitude B)) :=
    g_picture (posSemidef_self_mul_conjTranspose B).isHermitian
  have h := surplus_le (amplitude_in B) (gram (weights L))
  rw [surplus] at h
  simp only [envelope,visible_zero,cells,he]
  linarith only [h,phase_bound L B]

end StrongAdditivity.Bloch
