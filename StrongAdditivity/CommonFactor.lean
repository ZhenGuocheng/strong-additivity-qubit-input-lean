import StrongAdditivity.ThinFactor

/-! # A common right change of coordinates for two full column factors -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

theorem iso_factor (Q : Matrix E A ℂ) (hQ : Q.rank = Fintype.card A) :
    ∃ (V : ReferenceIsometry A E) (R S : CMatrix A), Q = V.matrix * R ∧ S * R = 1 := by
  obtain ⟨V,W,d,hd,he⟩ := thin_factor Q hQ
  let Z := realDiag (fun i => (d i)⁻¹)
  refine ⟨V,realDiag d * star (W : CMatrix A), (W : CMatrix A) * Z,
    he.trans (Matrix.mul_assoc ..), ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Z, show Z * realDiag d = 1 from realDiag_inv d hd,
    Matrix.mul_one, W.2.2]

def rightRotate (V : ReferenceIsometry A E) (W : BasisU A) : ReferenceIsometry A E where
  matrix := V.matrix * (W : CMatrix A)
  isometry := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V.matrixᴴ,
      V.isometry, Matrix.mul_one]
    exact W.2.1

theorem common_factor (P : Matrix B A ℂ) (Q : Matrix E A ℂ)
    (hP : P.rank = Fintype.card A) (hQ : Q.rank = Fintype.card A) :
    ∃ (U : ReferenceIsometry A B) (V : ReferenceIsometry A E) (d : A → ℝ) (T : CMatrix A),
      (∀ i, 0 < d i) ∧ P = U.matrix * realDiag d * T ∧ Q = V.matrix * T := by
  obtain ⟨V,R,S,he,hs⟩ := iso_factor Q hQ
  have hp : P * S * R = P := by rw [Matrix.mul_assoc, hs, Matrix.mul_one]
  have hr : (P * S).rank = Fintype.card A := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    exact hP.ge.trans ((congrArg Matrix.rank hp.symm).le.trans (Matrix.rank_mul_le_left _ _))
  obtain ⟨U,W,d,hd,hw⟩ := thin_factor (P * S) hr
  refine ⟨U, rightRotate V W, d, star (W : CMatrix A) * R, hd, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← hw, hp]
  · change Q = V.matrix * (W : CMatrix A) * (star (W : CMatrix A) * R)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (W : CMatrix A), W.2.2, Matrix.mul_one, ← he]

end StrongAdditivity
