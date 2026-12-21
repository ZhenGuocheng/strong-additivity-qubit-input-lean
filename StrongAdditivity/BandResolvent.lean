import StrongAdditivity.GreenAverage
import StrongAdditivity.GreenFrame
import StrongAdditivity.SpectralTest

/-! # A logarithmic estimate on a band controls the parallel sum there -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X T : CMatrix A} {U V : BasisU A} {s : Finset A} {d e : A → ℝ} {l : ℝ}

theorem compressed_green (hx : 0 ≤ X) (ht : 0 ≤ T) (he : inFrame U X = realDiag d)
    (hl : 0 < l) (hs : ∀ i ∈ s, d i ≤ 2*l)
    (hm : inFrame V (cut U s * middle X T l * cut U s) = realDiag e)
    (hp : ∀ j, 0 ≤ e j) (i : A) (hi : 0 < e i)
    {z : ℝ} (hz : z ∈ Icc l (2*l)) :
    e i * ((4*l)⁻¹)^2 ≤ expectation V i (cut U s * greenGap X T z * cut U s) := by
  let P := cut U s
  let R := green X z
  have hz' := hl.trans_le hz.1
  have hr : R.IsHermitian := (green_pd hx hz').isHermitian
  have hh : P * (P * middle X T l * P) = P * middle X T l * P := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cut_idem]
  have hv : expectation V i P = 1 := on_range hm hh i hi
  have hw := expectation_mono V i (cut_green_lower hx he hl hs hz' hz.2)
  rw [expectation_smul, hv, mul_one] at hw
  have hc : P * R = R * P := cut_green_comm hx he s hz'
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hi.le) ?_
  have h := expectation_square hm hp R i
  rw [hr.eq] at h
  apply h.trans
  apply expectation_mono
  rw [green_middle hx T hz']
  change R * (P * middle X T l * P) * R ≤ P * (R * middle X T z * R) * P
  have hh' := sandwich_cut_mono U s (middle_mono hx ht hl hz.1)
  have hb := conj_mono hh' R
  rw [hr.eq] at hb
  apply hb.trans_eq
  change R * (P * middle X T z * P) * R = _
  simp only [← Matrix.mul_assoc]
  rw [hc, Matrix.mul_assoc _ P R, hc, ← Matrix.mul_assoc]

theorem middle_compressed_le (hx : X.PosDef) (ht : 0 ≤ T) (he : inFrame U X = realDiag d)
    (hl : 0 < l) (hs : ∀ i ∈ s, d i ≤ 2*l) {b : ℝ} (hb : 0 ≤ b)
    (h : cut U s * (cfc Real.log (X+T) - cfc Real.log X) * cut U s ≤ b • (1 : CMatrix A)) :
    cut U s * middle X T l * cut U s ≤ (32 * b * l) • (1 : CMatrix A) := by
  have hm := parallelSum_nonneg (shifted_pd hx.posSemidef.nonneg hl) ht
  have hp : (cut U s * middle X T l * cut U s).PosSemidef := by
    simpa only [cut_adjoint, middle] using!
      (nonneg_iff_posSemidef.mp hm).conjTranspose_mul_mul_same (cut U s)
  let V := hp.isHermitian.eigenvectorUnitary
  let v := hp.isHermitian.eigenvalues
  apply diagonal_le_scalar V (hermitian_frame hp.isHermitian)
  intro i
  by_cases hi : 0 < v i
  · let Q := cut U s * atom V i * cut U s
    have hq : 0 ≤ Q := by
      simpa only [cut_adjoint] using
        ((nonneg_iff_posSemidef.mp (atom_nonneg V i)).conjTranspose_mul_mul_same (cut U s)).nonneg
    have ht₁ := local_green_bound hx ht hq hl (c := v i * ((4*l)⁻¹)^2) (by positivity) (by
      intro z hz
      unfold Q
      rw [atom_compress]
      exact compressed_green hx.posSemidef.nonneg ht he hl hs (hermitian_frame hp.isHermitian)
        hp.eigenvalues_nonneg i hi hz)
    have hu := expectation_mono V i h
    rw [expectation_smul, expectation_one, mul_one] at hu
    unfold Q at ht₁
    rw [atom_compress] at ht₁
    have hc := ht₁.trans hu
    change v i ≤ _
    field_simp at hc
    nlinarith
  · exact (le_of_not_gt hi).trans (by positivity)

end StrongAdditivity
