import StrongAdditivity.SVDGrams

/-! # Spectral moments of the relative logarithm on a perturbation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r : ℝ}

def logLeft (V : Matrix D F ℂ) := cfc Real.log (V * Vᴴ)

def logRight (V : Matrix D F ℂ) := cfc Real.log (Vᴴ * V)

def logDiff (V Z : Matrix D F ℂ) := logLeft V * Z - Z * logRight V

omit [DecidableEq F] in
theorem logLeft_herm (V : Matrix D F ℂ) : (logLeft V).IsHermitian := IsSelfAdjoint.cfc

omit [DecidableEq D] in
theorem logRight_herm (V : Matrix D F ℂ) : (logRight V).IsHermitian := IsSelfAdjoint.cfc

namespace SVDBasis
variable (s : SVDBasis V)

def freq (i j : s.A) := Real.log (s.vals i) - Real.log (s.vals j)

def moment (Z : Matrix D F ℂ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, f (s.freq i j) * Complex.normSq (s.coord Z i j)

def embed (W : CMatrix s.A) := s.L.matrix * W * s.R.matrixᴴ

theorem embed_ip (W T : CMatrix s.A) :
    ip (s.embed W) (s.embed T) = ip W T := congrArg Complex.re (hsInner_isometries W T s.L s.R)

theorem left_mul (W : CMatrix s.A) :
    logLeft V * s.embed W = s.embed (realDiag (fun i => Real.log (s.vals i)) * W) := by
  rw [embed, logLeft,← Matrix.mul_assoc,← Matrix.mul_assoc,s.left_cfc, Matrix.mul_assoc _ _ W,embed]

theorem right_mul (W : CMatrix s.A) :
    s.embed W * logRight V = s.embed (W * realDiag (fun i => Real.log (s.vals i))) := by
  have hh := congrArg Matrix.conjTranspose (s.right_cfc Real.log)
  change (logRight V * s.R.matrix)ᴴ = _ at hh
  rw [Matrix.conjTranspose_mul,(logRight_herm V).eq,Matrix.conjTranspose_mul,
    realDiag_adjoint] at hh
  rw [embed,Matrix.mul_assoc _ s.R.matrixᴴ,hh,embed]
  simp only [Matrix.mul_assoc]

theorem embed_logDiff (h : RelativeGram V Z r) :
    logDiff V Z = s.embed (Matrix.of fun i j => (s.freq i j : ℂ) * s.coord Z i j) := by
  have hh : s.embed (s.coord Z) = Z := s.embed_coord h
  conv_lhs => arg 2; rw [← hh]
  rw [logDiff,s.left_mul,s.right_mul]
  let R := realDiag fun i => Real.log (s.vals i)
  have he : R * s.coord Z - s.coord Z * R =
      Matrix.of fun i j => (s.freq i j : ℂ) * s.coord Z i j := by
    ext i j
    simp only [R,realDiag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.of_apply,freq,Complex.ofReal_sub]
    ring
  rw [← he]
  simp only [embed,Matrix.mul_sub,Matrix.sub_mul,R]

theorem moment_const (h : RelativeGram V Z r) (c : ℝ) :
    s.moment Z (fun _ => c) = c * hsSq Z := by
  rw [← s.coord_mass h,hsSq_sum]
  simp only [moment,Finset.mul_sum]

theorem moment_first (h : RelativeGram V Z r) :
    s.moment Z id = ip Z (logDiff V Z) := by
  have hh : s.embed (s.coord Z) = Z := s.embed_coord h
  rw [s.embed_logDiff h]
  conv_rhs => arg 1; rw [← hh]
  rw [s.embed_ip,ip,hsInner_apply,moment]
  simp only [Complex.re_sum,Matrix.of_apply,id_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul,mul_comm (star _),Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re]

theorem moment_second (h : RelativeGram V Z r) :
    s.moment Z (fun z => z^2) = hsSq (logDiff V Z) := by
  rw [s.embed_logDiff h,← HS_sq,← ip_self,s.embed_ip,ip_self,HS_sq,hsSq_sum]
  simp only [moment,Matrix.of_apply,map_mul,Complex.normSq_ofReal,sq]

theorem ip_logRight (h : RelativeGram V Z r) :
    ip Z (Z * logRight V) = ∑ i, ∑ j, Real.log (s.vals j) * Complex.normSq (s.coord Z i j) := by
  have hh : s.embed (s.coord Z) = Z := s.embed_coord h
  conv_lhs => rw [← hh]
  rw [s.right_mul,s.embed_ip,ip,hsInner_apply]
  simp only [Complex.re_sum,realDiag,Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,mul_comm (star _),Complex.star_def,Complex.mul_conj,mul_comm,
    ← Complex.ofReal_mul,Complex.ofReal_re]

end SVDBasis
end StrongAdditivity
