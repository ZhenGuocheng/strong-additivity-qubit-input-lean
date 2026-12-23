import StrongAdditivity.ResolventScalars
import StrongAdditivity.TraceDerivative

/-! # Entrywise integrals in the two-copy Schur complement -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {x y b : ℝ}

/-- The scalar integrand multiplying a squared matrix entry in the trial coefficient. -/
def integrand (x y z : ℝ) := 1/(1+z) - z / ((x+z)*(y+z))

theorem integrate_entry (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (integrand x y) (Ioi 0) ∧
    (∫ z in Ioi 0, integrand x y z) = Real.log y + x * dslope Real.log y x := by
  have he : integrand x y =ᵐ[volume.restrict (Ioi 0)]
      (fun z => -Six.reduced y z + x * Six.resProduct y x z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hp : 0 < z := hz
    rw [integrand,Six.reduced,Six.resProduct]
    field_simp
    ring
  obtain ⟨hi,ha⟩ := Six.reduced_integral hy
  obtain ⟨hj,hb⟩ := Six.product_integral hy hx
  refine ⟨(hi.neg.add (hj.const_mul _)).congr he.symm,?_⟩
  have hi' : IntegrableOn (fun z => -Six.reduced y z) (Ioi 0) := hi.neg
  rw [integral_congr_ae he,integral_add hi' (hj.const_mul x),integral_neg,
    integral_const_mul,ha,hb,neg_neg]

theorem entry_coefficient (hx : 0 < x) (hy : 0 < y) :
    (∫ z in Ioi 0, integrand x y z) = dslope phi y x := by
  rw [(integrate_entry hx hy).2]
  by_cases he : x = y
  · subst x
    rw [dslope_same,dslope_same,(Real.hasDerivAt_log hy.ne').deriv,(deriv_phi hy).deriv,
      mul_inv_cancel₀ hy.ne']
  rw [dslope_of_ne _ he,dslope_of_ne _ he,slope_def_field,slope_def_field,phi,phi]
  field_simp [sub_ne_zero.mpr he]
  ring

def major (b y z : ℝ) := y^2/(b^2*y+z)^2

theorem integrate_major (hb : 0 < b) (hy : 0 < y) :
    IntegrableOn (major b y) (Ioi 0) ∧
    (∫ z in Ioi 0, major b y z) = y/b^2 := by
  have he : major b y = fun z => y^2 * Six.resProduct (b^2*y) (b^2*y) z := by
    funext z
    rw [major,Six.resProduct,add_comm z,div_eq_mul_inv,← inv_pow,sq (b^2*y+z)⁻¹]
  obtain ⟨hi,ha⟩ := Six.single_integral (mul_pos (sq_pos_of_pos hb) hy)
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,ha]
  field_simp

end StrongAdditivity.Shear
