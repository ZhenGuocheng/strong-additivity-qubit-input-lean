import StrongAdditivity.HilbertSchmidt
import StrongAdditivity.MatrixSlope
import Mathlib.Analysis.Calculus.MeanValue

/-! # An endpoint bound in Hilbert–Schmidt norm -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A]

theorem path_HS {F D : ℝ → CMatrix A} {r : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (D t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, HS (D t) ≤ r) : HS (F 1 - F 0) ≤ r := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := F) (f' := D) (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => hb t (Ico_subset_Icc_self ht))

end StrongAdditivity
