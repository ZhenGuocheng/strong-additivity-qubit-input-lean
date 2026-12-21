import StrongAdditivity.MixVariation
import StrongAdditivity.Gain
import StrongAdditivity.Rectangular

/-! # Convexity and increasing increments of the trace entropy on the closed cone -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y Z T : CMatrix A} {a b : ℝ}

theorem g_supporting (hx : X.PosDef) (hy : Y.PosDef) :
    gVelocity X (Y-X) ≤ g Y - g X := by
  have h₁ : (X + (Y-X)).PosDef := by rwa [add_sub_cancel]
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 1) :=
    deriv_g_line hx.isHermitian (hy.isHermitian.sub hx.isHermitian) (pd_between hx h₁ ht)
  have hh := taylor_lower (c := 0) zero_le_one (fun t ht => (h₂ t ht).1)
    (fun t ht => ⟨_,(h₂ t ht).2,logForm_nonneg (pd_between hx h₁ ht) _⟩)
  simpa using hh

theorem g_convex_pd (hx : X.PosDef) (hy : Y.PosDef) (hz : Z.PosDef)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (he : Z = a • X + b • Y) :
    g Z ≤ a*g X + b*g Y := by
  have h₁ := mul_le_mul_of_nonneg_left (g_supporting hz hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (g_supporting hz hy) hb
  have h₃ : a * gVelocity Z (X - Z) + b * gVelocity Z (Y - Z) = 0 := by
    have hu : a • (X-Z) + b • (Y-Z) = 0 := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hs,one_smul,← he, sub_self]
    change a * trPair _ _ + b * trPair _ _ = _
    rw [← trPair_smul,← trPair_smul,← trPair_add,hu,trPair,Matrix.mul_zero,Matrix.trace_zero,
      Complex.zero_re]
  linarith [congrArg (fun t => t*g Z) hs]

theorem g_shift_limit (hx : 0 ≤ X) :
    Tendsto (fun ε : ℝ => g (X + ε • (1 : CMatrix A))) (𝓝[>] 0) (𝓝 (g X)) := by
  have hc : Continuous (fun ε : ℝ => g (X + ε • (1 : CMatrix A))) :=
    continuous_g_hermitian (continuous_const.add (continuous_id'.smul continuous_const))
      (fun t => (nonneg_iff_posSemidef.mp hx).isHermitian.add
        (isHermitian_one.smul (show IsSelfAdjoint t from rfl)))
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem g_convex (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (he : Z = a • X + b • Y) :
    g Z ≤ a*g X + b*g Y := by
  have hz : 0 ≤ Z := he.symm ▸ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  refine le_of_tendsto_of_tendsto (g_shift_limit hz)
    (((g_shift_limit hx).const_mul a).add ((g_shift_limit hy).const_mul b)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine g_convex_pd (shifted_pd hx hε) (shifted_pd hy hε) (shifted_pd hz hε) ha hb hs ?_
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul,he]

theorem g_increment_pd (hx : X.PosDef) (hy : Y.PosDef) (hxy : X ≤ Y) (ht : 0 ≤ T) :
    g (X+T) - g X ≤ g (Y+T) - g Y := by
  have h₁ := nonneg_iff_posSemidef.mp ht
  have h₀ := increment_nonneg (f := fun s : ℝ => g (Y + s • T) - g (X + s • T))
    zero_le_one (by
      intro t h
      have hx' := hx.add_posSemidef (h₁.smul h.1)
      have hy' := hy.add_posSemidef (h₁.smul h.1)
      have dl := (deriv_g_line hx.isHermitian h₁.isHermitian hx').1
      have du := (deriv_g_line hy.isHermitian h₁.isHermitian hy').1
      refine ⟨_,du.sub dl, sub_nonneg.mpr ?_⟩
      change trPair _ T ≤ trPair _ T
      rw [trPair_comm, trPair_comm _ T]
      exact trPair_mono ht (add_le_add (log_order hx' (add_le_add hxy le_rfl)) le_rfl))
  simp only [one_smul,zero_smul,add_zero] at h₀
  linarith

theorem g_increment (hx : 0 ≤ X) (hxy : X ≤ Y) (ht : 0 ≤ T) :
    g (X+T) - g X ≤ g (Y+T) - g Y := by
  have hy := hx.trans hxy
  refine le_of_tendsto_of_tendsto
    ((g_shift_limit (add_nonneg hx ht)).sub (g_shift_limit hx))
    ((g_shift_limit (add_nonneg hy ht)).sub (g_shift_limit hy)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change g (X+T+ε • 1) - _ ≤ g (Y+T+ε • 1) - _
  rw [add_right_comm X T, add_right_comm Y T]
  exact g_increment_pd (shifted_pd hx hε) (shifted_pd hy hε) (add_le_add hxy le_rfl) ht

theorem mixGain_mono (hx : 0 ≤ X) (hxy : X ≤ Y) (ht : 0 ≤ T) :
    mixGain X T ≤ mixGain Y T := sub_le_sub (g_increment hx hxy ht) le_rfl

theorem mixGain_nonneg (hx : 0 ≤ X) (ht : 0 ≤ T) : 0 ≤ mixGain X T := by
  have h := g_increment (show (0 : CMatrix A) ≤ 0 from le_rfl) hx ht
  rw [zero_add,g_zero,sub_zero] at h
  exact sub_nonneg.mpr h

end StrongAdditivity
