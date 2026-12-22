import StrongAdditivity.FiniteGrowth

/-! # A fixed mesh exponent exceeding a common polynomial degree by three -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DecayScale

def large (s : DecayScale) (j : ℕ) := √((s.x j)⁻¹)
def spacing (s : DecayScale) (k j : ℕ) := (s.large j ^ k)⁻¹

variable (s : DecayScale)

theorem large_lower (j : ℕ) : 1 ≤ s.large j :=
  Real.one_le_sqrt.mpr ((one_le_inv₀ (s.pos j)).mpr (s.small j))

theorem large_pos (j : ℕ) : 0 < s.large j := zero_lt_one.trans_le (s.large_lower j)

theorem large_sq (j : ℕ) : s.large j ^ 2 = (s.x j)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (s.pos j).le)

theorem spacing_pos (k j : ℕ) : 0 < s.spacing k j := inv_pos.mpr (pow_pos (s.large_pos j) k)

theorem spacing_le (k j : ℕ) : s.spacing k j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (s.large_lower j))

theorem inv_spacing (k : ℕ) : s.Moderate (fun j => (s.spacing k j)⁻¹) := by
  simp only [spacing,inv_inv]
  exact (Moderate.inv_scale s).sqrt.pow k

theorem spacing_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (s.spacing k) atTop (𝓝 0) := by
  have hh := s.limit.sqrt.pow k
  unfold spacing
  simpa only [large,Real.sqrt_inv,inv_pow,inv_inv,Real.sqrt_zero,zero_pow hk.ne']
    using hh

theorem spacing_cancel (k d j : ℕ) :
    s.large j ^ d * s.spacing (d+k) j = s.spacing k j := by
  rw [spacing,spacing,pow_add,mul_inv,mul_inv_cancel_left₀ (pow_pos (s.large_pos j) d).ne']

theorem spacing_product_limit (d : ℕ) :
    Tendsto (fun j => s.large j ^ d * s.spacing (d+3) j) atTop (𝓝 0) := by
  simp only [spacing_cancel]
  exact s.spacing_limit (by decide)

variable {s} {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {I : Type} [Fintype I] {M : I → SeqMat A}

theorem common_degree (h : ∀ i, s.Poly (M i)) :
    ∃ d : ℕ, ∀ᶠ j in atTop, ∀ i, ‖M i j‖ ≤ s.large j ^ d := by
  obtain ⟨b,hb,_,he⟩ := Poly.uniform h
  obtain ⟨d,hd⟩ := hb
  refine ⟨2*d,?_⟩
  filter_upwards [hd] with j hj i
  rw [pow_mul,large_sq,inv_pow]
  exact (he j i).trans ((le_abs_self _).trans hj)

end DecayScale

end StrongAdditivity
