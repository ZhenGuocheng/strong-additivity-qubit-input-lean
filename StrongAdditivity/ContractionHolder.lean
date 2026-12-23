import StrongAdditivity.PhaseDifference
import StrongAdditivity.GammaScale

/-! # Hölder estimates for left and right contractions -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {L : Matrix C A ℂ} {R : Matrix D B ℂ} {M N : Matrix A B ℂ}

theorem comm_holder (hl : Lᴴ*L ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : HS M ≤ r) (hn : HS N ≤ 2*r) (hd : HS (M-N) ≤ t*r) :
    HS (comm L M - comm L N) ≤ 202 * r * √t := by
  have hh := Real.sqrt_pos.mpr ht
  have hh' := Real.sqrt_le_one.mpr ht'
  apply (mul_le_mul_iff_right₀ hh).mp
  have he : √t * (202 * r * √t) = 202 * t * r := by
    rw [show √t * (202*r*√t) = 202*(√t)^2*r by ring,Real.sq_sqrt ht.le]
  rw [he]
  have hg := quotient_bound M N hl hh hh'
  rw [Real.sq_sqrt ht.le] at hg
  linarith only [hg,hd,mul_le_mul_of_nonneg_left hm ht.le,mul_le_mul_of_nonneg_left hn ht.le]

omit [DecidableEq A] [DecidableEq D] in
theorem contraction_right (hr : Rᴴ*R ≤ 1) (M : Matrix A B ℂ) :
    HS (M * Rᴴ) ≤ HS M := by
  rw [← HS_adj,conjTranspose_mul,conjTranspose_conjTranspose]
  simpa only [HS_adj] using contraction Mᴴ hr

def both (L : Matrix C A ℂ) (R : Matrix D B ℂ) (M : Matrix A B ℂ) :=
  gamma (L*M*Rᴴ) - L * gamma M * Rᴴ

theorem both_comm (L : Matrix C A ℂ) (R : Matrix D B ℂ) (M : Matrix A B ℂ) :
    both L R M = comm L (M*Rᴴ) + L * (comm R Mᴴ)ᴴ := by
  rw [both,comm,comm,conjTranspose_sub,← gamma_adjoint,conjTranspose_mul,
    conjTranspose_mul,← gamma_adjoint,conjTranspose_conjTranspose,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

theorem both_holder (hl : Lᴴ*L ≤ 1) (hr : Rᴴ*R ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : HS M ≤ r) (hn : HS N ≤ 2*r) (hd : HS (M-N) ≤ t*r) :
    HS (both L R M - both L R N) ≤ 404 * r * √t := by
  have ha : HS (M*Rᴴ-N*Rᴴ) ≤ t*r := by
    rw [← Matrix.sub_mul]
    exact (contraction_right hr _).trans hd
  have h₁ := comm_holder hl ht ht' ((contraction_right hr M).trans hm)
    ((contraction_right hr N).trans hn) ha
  have hb : HS (Mᴴ-Nᴴ) ≤ t*r := by rwa [← conjTranspose_sub,HS_adj]
  have h₂ := comm_holder hr ht ht' ((HS_adj M).trans_le hm)
    ((HS_adj N).trans_le hn) hb
  rw [both_comm,both_comm L R N,add_sub_add_comm,← Matrix.mul_sub,← conjTranspose_sub]
  refine (HS_add _ _).trans ((add_le_add h₁ ((contraction _ hl).trans
    ((HS_adj _).trans_le h₂))).trans ?_)
  exact le_of_eq (by ring)

end StrongAdditivity.Imaginary
