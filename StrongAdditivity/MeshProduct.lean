import StrongAdditivity.PolynomialMesh
import StrongAdditivity.VanishingHS

/-! # The product error at a mesh of order three beyond the norm growth rate -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator

theorem rounded_product_bound {B : Type} [Fintype B] [DecidableEq B]
    {X Y R S : CMatrix B} {δ b : ℝ} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hx : ‖X‖ ≤ b) (hy : ‖Y‖ ≤ b) (hr : ‖X - R‖ ≤ δ/2) (hs : ‖Y - S‖ ≤ δ/2) :
    ‖X * Y - R * S‖ ≤ 2 * (b * δ) := by
  have he : X*Y-R*S = (X-R)*Y+R*(Y-S) := by rw [sub_mul,mul_sub]; abel
  have hv : ‖R‖ ≤ 2*b := by
    have ht := norm_sub_le X (X-R)
    rw [sub_sub_cancel] at ht
    linarith
  have hδ := (norm_nonneg _).trans hr
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  apply (add_le_add (mul_le_mul hr hy (norm_nonneg _) hδ)
    (mul_le_mul hv hs (norm_nonneg _) (by linarith))).trans
  nlinarith

open DecayScale Filter Topology
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y Z V U D : SeqMat A}
variable {d : ℕ} {C : ℝ}

theorem midpoint_limit (hD : ∀ j, HS (D j) ≤ C)
    (h : ∀ j, ‖X j - Y j‖ ≤ s.spacing (d+3) j/2) :
    VanishingHS (X*D) (Y*D) := by
  apply small_factor hD (Eventually.of_forall h)
  simpa only [zero_div] using
    (s.spacing_limit (k := d+3) (by omega)).div_const 2

theorem product_limit (hD : ∀ j, HS (D j) ≤ C)
    (hx : ∀ᶠ j in atTop, ‖X j‖ ≤ s.large j ^ d)
    (hz : ∀ᶠ j in atTop, ‖Z j‖ ≤ s.large j ^ d)
    (hy : ∀ j, ‖X j - Y j‖ ≤ s.spacing (d+3) j/2)
    (hv : ∀ j, ‖Z j - V j‖ ≤ s.spacing (d+3) j/2) :
    VanishingHS (X*Z*D) (Y*V*D) := by
  have ht := (s.spacing_product_limit d).const_mul 2
  rw [mul_zero] at ht
  apply small_factor hD _ ht
  filter_upwards [hx,hz] with j hj hk
  exact rounded_product_bound (one_le_pow₀ (s.large_lower j)) (s.spacing_le _ _) hj hk
    (hy j) (hv j)

end StrongAdditivity
