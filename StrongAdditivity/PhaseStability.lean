import StrongAdditivity.SingularLipschitz
import StrongAdditivity.MixedPhases
import StrongAdditivity.HSProduct

/-! # Uniform Lipschitz estimate along the mixed power path -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

variable {L : Matrix C A ℂ} (M N : Matrix A B ℂ)

omit [DecidableEq B] [DecidableEq C] in
theorem contraction (hl : Lᴴ*L ≤ 1) : HS (L*M) ≤ HS M := by
  simpa using HS_mul_of_le (L := L) (r := 1) zero_le_one (by simpa using hl) M

omit [DecidableEq B] in
theorem phase_left (hx : X.IsHermitian) (t : ℝ) : HS (unitPhase X t * M) ≤ HS M :=
  contraction M (phase_unit hx t).1.le

omit [DecidableEq A] in
theorem phase_right {T : CMatrix B} (ht : T.IsHermitian) (t : ℝ) :
    HS (M * unitPhase T t) ≤ HS M := by
  rw [← HS_adj,conjTranspose_mul,← HS_adj M]
  exact contraction _ (by rw [conjTranspose_conjTranspose,(phase_unit ht t).2])

theorem phase_change (ht : |t| ≤ 1) :
    HS ((unitPhase (M*Mᴴ) t - unitPhase (N*Nᴴ) t) * N) ≤ 5 * HS (M-N) := by
  have he : (unitPhase (M*Mᴴ) t - unitPhase (N*Nᴴ) t) * N =
      singular t M - singular t N - unitPhase (M*Mᴴ) t * (M-N) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,phase_gram M,phase_gram N,singular,singular]
    abel
  rw [he]
  refine (HS_sub _ _).trans ((add_le_add (singular_bound M N ht)
    (phase_left (M-N) (posSemidef_self_mul_conjTranspose M).isHermitian t)).trans ?_)
  exact le_of_eq (by ring)

def path (L : Matrix C A ℂ) (M : Matrix A B ℂ) (t : ℝ) :=
  motion ((L*M)*(L*M)ᴴ) (Mᴴ*M) (L*M) t

theorem path_lipschitz (hl : Lᴴ*L ≤ 1) (ht : |t| ≤ 1) :
    HS (path L M t - path L N t) ≤ 9 * HS (M-N) := by
  let U := unitPhase ((L*M)*(L*M)ᴴ) (-t)
  let V := unitPhase ((L*N)*(L*N)ᴴ) (-t)
  have he : path L M t - path L N t =
      U * (L * (singular t M - singular t N)) +
      ((U-V) * (L*N)) * unitPhase (Nᴴ*N) t := by
    unfold path motion singular U V
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have hn : |(-t)| ≤ 1 := by rwa [abs_neg]
  have h₁ := (phase_left (L * (singular t M - singular t N))
    (posSemidef_self_mul_conjTranspose (L*M)).isHermitian (-t)).trans
    ((contraction _ hl).trans (singular_bound M N ht))
  have h₂ := (phase_right ((U-V)*(L*N))
    (posSemidef_conjTranspose_mul_self N).isHermitian t).trans (phase_change (L*M) (L*N) hn)
  rw [← Matrix.mul_sub] at h₂
  rw [he]
  apply (HS_add _ _).trans
  exact (add_le_add h₁ h₂).trans (by linarith only [contraction (M-N) hl])

end StrongAdditivity.Imaginary
