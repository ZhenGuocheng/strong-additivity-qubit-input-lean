import StrongAdditivity.ParallelSum

/-! # Order control of a Hermitian perturbation and its inverse-weighted square -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

structure RelativeOrder (X D : CMatrix A) (c : ℝ) : Prop where
  pos : 0 ≤ c
  lower : (-c) • X ≤ D
  upper : D ≤ c • X

omit [DecidableEq A] [Fintype A] in
theorem RelativeOrder.add (h : RelativeOrder X D c) (k : RelativeOrder X H r) :
    RelativeOrder X (D+H) (c+r) := by
  refine ⟨add_nonneg h.pos k.pos,?_,?_⟩
  · rw [neg_add,add_smul]
    exact add_le_add h.lower k.lower
  rw [add_smul]
  exact add_le_add h.upper k.upper

omit [DecidableEq A] in
theorem RelativeOrder.scale (h : RelativeOrder X D c) (hr : 0 ≤ r) :
    RelativeOrder X (r • D) (r*c) := by
  refine ⟨mul_nonneg hr h.pos,?_,?_⟩
  · rw [← mul_neg,mul_smul]
    exact smul_le_smul_of_nonneg_left h.lower hr
  rw [mul_smul]
  exact smul_le_smul_of_nonneg_left h.upper hr

theorem RelativeOrder.square (h : RelativeOrder X D c) (hx : X.PosDef) :
    D * X⁻¹ * D ≤ c^2 • X := by
  rcases h.pos.eq_or_lt with he|hp
  · subst c
    have hh := le_antisymm h.upper (show (0:ℝ) • X ≤ D by simpa only [neg_zero] using h.lower)
    rw [zero_smul] at hh
    simp [hh]
  let Q := c • X + D
  have hq : 0 ≤ Q := by
    have ha := h.lower
    rw [neg_smul] at ha
    rw [show Q = D + c • X by unfold Q; rw [add_comm]]
    exact neg_le_iff_add_nonneg.mp ha
  have hb : Q ≤ (2*c) • X := by
    rw [two_mul,add_smul]
    exact add_le_add le_rfl h.upper
  have hc := mul_pos zero_lt_two hp
  have hh := compression_inverse_le (hx.smul hc) hq hb
  rw [pd_inv_smul hx hc,Matrix.mul_smul,Matrix.smul_mul] at hh
  have hu := smul_le_smul_of_nonneg_left hh hc.le
  rw [smul_inv_smul₀ hc.ne'] at hu
  unfold Q at hu
  rw [Matrix.add_mul,Matrix.smul_mul,pd_mul_inv hx,Matrix.mul_add,
    Matrix.add_mul,Matrix.add_mul] at hu
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_assoc D X⁻¹ X,
    pd_inv_mul hx,Matrix.mul_one,smul_add] at hu
  apply le_of_add_le_add_left (a := c • (c • X) + c • D + c • D)
  convert hu using 1
  · abel
  · simp only [sq,smul_smul,two_mul,add_smul,add_mul]; abel

omit [Fintype A] [DecidableEq A] in
theorem RelativeOrder.hermitian (h : RelativeOrder X D c) (hx : X.IsHermitian) :
    D.IsHermitian := by
  have ha := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h.upper)).isHermitian
  have hh := (hx.smul (show IsSelfAdjoint c by exact star_trivial c)).sub ha
  rwa [sub_sub_cancel] at hh

theorem RelativeOrder.norm (h : RelativeOrder (1 : CMatrix A) D c) : ‖D‖ ≤ c := by
  have hh := h.hermitian isHermitian_one
  have hs := h.square PosDef.one
  rw [inv_one,Matrix.mul_one] at hs
  have hu : Dᴴ * D ≤ algebraMap ℝ (CMatrix A) (c^2) := by
    rw [hh.eq,Algebra.algebraMap_eq_smul_one]
    exact hs
  have he := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c)
    (posSemidef_conjTranspose_mul_self D).nonneg).mpr hu
  rw [← Matrix.star_eq_conjTranspose,CStarRing.norm_star_mul_self,← sq] at he
  exact le_of_sq_le_sq he h.pos

end StrongAdditivity.IntegralProbe
