import StrongAdditivity.ScalarScaling

/-! # Rectangular block isometries and zero padding -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D I E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem g_zero : g (0 : CMatrix A) = 0 := by
  simpa using g_diagonal (fun _ : A => 0)

omit [DecidableEq B] in
theorem G_zero : G (0 : Matrix A B ℂ) = 0 := by simp [G, g_zero]

omit [DecidableEq A] [DecidableEq B] in
theorem hsInner_transpose (X Y : Matrix A B ℂ) : hsInner Xᵀ Yᵀ = hsInner X Y := by
  rw [hsInner_apply, hsInner_apply, Finset.sum_comm]
  rfl

theorem coeff_representation [Nonempty A] [Nonempty B] (X : Matrix A B ℂ) :
    ∃ (c : ℂ) (x : PureVector (A × B)), X = c • coeff x.amp := by
  let v (p : A × B) := X p.1 p.2
  exact ⟨Real.sqrt (mass v), normalized v, congrArg coeff (sqrt_smul_normalized v).symm⟩

theorem G_transpose (X : Matrix A B ℂ) : G Xᵀ = G X := by
  cases isEmpty_or_nonempty A
  · rw [Subsingleton.elim X 0, Matrix.transpose_zero, G_zero, G_zero]
  cases isEmpty_or_nonempty B
  · rw [Subsingleton.elim X 0, Matrix.transpose_zero, G_zero, G_zero]
  obtain ⟨c, x, rfl⟩ := coeff_representation X
  rw [Matrix.transpose_smul, G_smul, G_smul, hsInner_transpose, G_unit, G,
    ← pure_right, g_state, ← entropy_complement]
  rfl

omit [DecidableEq C] in
theorem G_right (X : Matrix A B ℂ) (R : Matrix B C ℂ) (hR : R * Rᴴ = 1) :
    G (X * R) = G X := by
  rw [G, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X R,
    hR, Matrix.mul_one]
  rfl

theorem G_left (X : Matrix A B ℂ) (L : Matrix C A ℂ) (hL : Lᴴ * L = 1) :
    G (L * X) = G X := by
  rw [← G_transpose (L * X), Matrix.transpose_mul, G_right, G_transpose]
  change Lᵀ * Lᴴᵀ = 1
  rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]

theorem G_isometries (X : Matrix A B ℂ) (L : ReferenceIsometry A C)
    (R : ReferenceIsometry B D) :
    G (L.matrix * X * R.matrixᴴ) = G X := by
  rw [G_right, G_left X _ L.isometry]
  rw [Matrix.conjTranspose_conjTranspose, R.isometry]

theorem hsInner_isometries (X Y : Matrix A B ℂ) (L : ReferenceIsometry A C)
    (R : ReferenceIsometry B D) :
    hsInner (L.matrix * X * R.matrixᴴ) (L.matrix * Y * R.matrixᴴ) = hsInner X Y := by
  rw [hsInner, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L.matrixᴴ L.matrix, L.isometry, Matrix.one_mul,
    Matrix.trace_mul_comm R.matrix, Matrix.mul_assoc, Matrix.mul_assoc, R.isometry, Matrix.mul_one]
  rfl

def transportBlocks (Y : I → Matrix A B ℂ) (L : ReferenceIsometry A C)
    (R : ReferenceIsometry B D) (i : I) := L.matrix * Y i * R.matrixᴴ

omit [DecidableEq I] in
theorem tupleMass_transport (Y : I → Matrix A B ℂ) (L : ReferenceIsometry A C)
    (R : ReferenceIsometry B D) :
    tupleMass (transportBlocks Y L R) = tupleMass Y := by
  simp only [tupleMass, transportBlocks, hsInner_isometries]

omit [DecidableEq I] in
theorem blockCost_transport (M : CMatrix I) (Y : I → Matrix A B ℂ) (L : ReferenceIsometry A C)
    (R : ReferenceIsometry B D) :
    blockCost M (transportBlocks Y L R) = blockCost M Y := by
  simp only [blockCost, transportBlocks, hsInner_isometries]

end StrongAdditivity
