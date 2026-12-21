import StrongAdditivity.PhaseDomain
import StrongAdditivity.Polar

/-! # Approximating a square block tuple from within positive Gram floors -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder

variable {A I : Type} [Fintype A] [DecidableEq A]

theorem polar_form (Y : CMatrix A) :
    ∃ U : BasisU A, Y = CFC.sqrt (Y*Yᴴ) * (U : CMatrix A) := by
  obtain ⟨W,hW⟩ := polar_right Y
  have hs : Y*Yᴴ = Y * (W : CMatrix A) * (Y * (W : CMatrix A)) := by
    conv_rhs => rhs; rw [← hW.isHermitian.eq]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Y (W : CMatrix A),
      show (W : CMatrix A) * (W : CMatrix A)ᴴ = 1 from W.2.2, Matrix.mul_one]
  refine ⟨star W,?_⟩
  rw [hs, CFC.sqrt_mul_self _ hW.nonneg, Matrix.mul_assoc,
    show (W : CMatrix A) * ((star W : BasisU A) : CMatrix A) = 1 from W.2.2, Matrix.mul_one]

theorem add_floor {H : CMatrix A} (hh : 0 ≤ H) {s : ℝ} (hs : 0 ≤ s) :
    s^2 • (1 : CMatrix A) ≤ (H + s • (1 : CMatrix A)) * (H + s • (1 : CMatrix A)) := by
  have hp := nonneg_iff_posSemidef.mp hh
  have h : 0 ≤ H*H := by simpa only [hp.isHermitian.eq] using (posSemidef_self_mul_conjTranspose H).nonneg
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,Matrix.mul_one,smul_smul,sq]
  exact le_add_of_nonneg_of_le (add_nonneg h (smul_nonneg hs hh))
    (le_add_of_nonneg_left (smul_nonneg hs hh))

theorem shifted_polar {Y : CMatrix A} {U : BasisU A}
    (he : Y = CFC.sqrt (Y*Yᴴ) * (U : CMatrix A)) {s : ℝ} (hs : 0 ≤ s) :
    let V := Y + s • (U : CMatrix A)
    s^2 • (1 : CMatrix A) ≤ V*Vᴴ ∧ s^2 • (1 : CMatrix A) ≤ Vᴴ*V := by
  let H := CFC.sqrt (Y*Yᴴ)
  let D := H + s • (1 : CMatrix A)
  have h : 0 ≤ H := CFC.sqrt_nonneg _
  have hh := (nonneg_iff_posSemidef.mp (add_nonneg h (smul_nonneg hs zero_le_one))).isHermitian
  have eq : Y + s • (U : CMatrix A) = D * (U : CMatrix A) := by
    rw [show D = H + s • (1 : CMatrix A) from rfl,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul, ← show Y = H * (U : CMatrix A) from he]
  have hm : Dᴴ = D := hh.eq
  have hu : (U : CMatrix A)ᴴ * (U : CMatrix A) = 1 := U.2.1
  have hu' : (U : CMatrix A) * (U : CMatrix A)ᴴ = 1 := U.2.2
  have hv : s^2 • (1 : CMatrix A) ≤ D*D := add_floor h hs
  dsimp only
  rw [eq, Matrix.conjTranspose_mul, hm]
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc D, hu', Matrix.mul_one]
    exact hv
  · have h₁ := conj_mono hv (U : CMatrix A)
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu] at h₁
    simpa only [Matrix.mul_assoc] using h₁

variable [Fintype I]

theorem gramFloor_near {Y : I → CMatrix A} (hm : tupleMass Y < 2)
    {f : (I → CMatrix A) → ℝ} (hf : Continuous f) {z : ℝ} (hz : z < f Y)
    (hc : Continuous (tupleMass (I := I) (D := A) (F := A))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Z ∈ gramDomain I A A δ, z < f Z := by
  choose U hu using fun i => polar_form (Y i)
  let path := fun s : ℝ => Y + s • (fun i => (U i : CMatrix A))
  have hp : Continuous path := continuous_const.add (continuous_id'.smul continuous_const)
  have he : path 0 = Y := by simp [path]
  have h₁ := ((hc.comp hp).tendsto 0).eventually
    (gt_mem_nhds (show (tupleMass ∘ path) 0 < 2 by simpa [he] using hm))
  have h₂ := ((hf.comp hp).tendsto 0).eventually
    (lt_mem_nhds (show z < (f ∘ path) 0 by simpa [he] using hz))
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ha,hb⟩ := (h₃.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t^2,by positivity,path t,⟨le_of_lt ha,fun i => shifted_polar (hu i) ht.le⟩,hb⟩

end StrongAdditivity
