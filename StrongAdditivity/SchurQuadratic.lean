import StrongAdditivity.HSProduct
import StrongAdditivity.AtomTop

/-! # Positive block matrices and their scalar quadratic majorants -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
    {P : ℤ → CMatrix A} {s : Finset ℤ} {H : CMatrix A} {B : ℝ}

omit [DecidableEq A] in
theorem HS_finset (s : Finset ℤ) (f : ℤ → CMatrix A) :
    HS (∑ i ∈ s, f i) ≤ ∑ i ∈ s, HS (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (HS_add _ _).trans (add_le_add le_rfl ih)

theorem split_mass (Y : CMatrix A) (hp : ∀ i ∈ s, (P i)ᴴ = P i ∧ P i * P i = P i)
    (hu : ∑ i ∈ s, P i = 1) :
    ∑ i ∈ s, HS (P i * Y) ^ 2 = hsSq Y := by
  have he (i : ℤ) (hi : i ∈ s) : HS (P i * Y) ^ 2 = trPair (Y*Yᴴ) (P i) := by
    obtain ⟨ha,hb⟩ := hp i hi
    rw [HS_sq,hsSq,Matrix.conjTranspose_mul,ha,← Matrix.mul_assoc,
      Matrix.mul_assoc (P i) Y,Matrix.trace_mul_cycle,hb,trPair,Matrix.trace_mul_comm]
  rw [Finset.sum_congr rfl he]
  unfold trPair
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,hu,Matrix.mul_one]
  rfl

theorem block_quadratic (Y : CMatrix A) (hh : 0 ≤ H) (hB : 0 ≤ B)
    (hp : ∀ i ∈ s, (P i)ᴴ = P i ∧ P i * P i = P i) (hu : ∑ i ∈ s, P i = 1)
    {f : ℤ → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hc : ∀ i ∈ s, P i * H * P i ≤ (B * f i ^ 2) • (1 : CMatrix A)) :
    trPair (Y * Yᴴ) H ≤ B * (∑ i ∈ s, f i * HS (P i * Y)) ^ 2 := by
  let R := CFC.sqrt H
  have he : Rᴴ * R = H := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hh
  have hw : (∑ i ∈ s, R * P i * (P i * Y)) = R * Y := by
    calc
      _ = ∑ i ∈ s, R * P i * Y := Finset.sum_congr rfl fun i hi => by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc R,(hp i hi).2]
      _ = _ := by rw [← Matrix.sum_mul,← Matrix.mul_sum,hu,Matrix.mul_one]
  have hr : HS (R*Y) ≤ √B * ∑ i ∈ s, f i * HS (P i * Y) := by
    rw [← hw,Finset.mul_sum]
    refine (HS_finset s (fun i => R * P i * (P i * Y))).trans (Finset.sum_le_sum fun i hi => ?_)
    change HS (R * P i * (P i * Y)) ≤ √B * (f i * HS (P i * Y))
    rw [← mul_assoc (√B)]
    refine HS_mul_of_le (L := R * P i) (mul_nonneg (Real.sqrt_nonneg B) (hf i hi)) ?_ (P i * Y)
    rw [Matrix.conjTranspose_mul,(hp i hi).1,← Matrix.mul_assoc,Matrix.mul_assoc (P i) Rᴴ,
      he,mul_pow,Real.sq_sqrt hB]
    exact hc i hi
  have ha := pow_le_pow_left₀ (HS_nonneg _) hr 2
  rw [HS_sq,hsSq,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc R Y,
    Matrix.trace_mul_cycle,he,Matrix.trace_mul_comm,mul_pow,Real.sq_sqrt hB] at ha
  exact ha

theorem scalar_of_tests (hh : 0 ≤ H) (h : ∀ Y : CMatrix A,
    trPair (Y * Yᴴ) H ≤ B * hsSq Y) : H ≤ B • (1 : CMatrix A) := by
  have he := (nonneg_iff_posSemidef.mp hh).isHermitian
  let U := he.eigenvectorUnitary
  apply diagonal_le_scalar U (hermitian_frame he)
  intro i
  have hi := h (atom U i)
  rw [hsSq,(nonneg_iff_posSemidef.mp (atom_nonneg U i)).isHermitian.eq,atom_idem,
    atom_trace,mul_one,atom_test,expectation_diag U i (hermitian_frame he)] at hi
  exact hi

end StrongAdditivity.IntegralProbe
