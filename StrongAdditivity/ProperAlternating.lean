import StrongAdditivity.SkewFrame
import StrongAdditivity.RankAlternating

/-! # Proper subspaces of the three-dimensional alternating space -/

noncomputable section
namespace StrongAdditivity.RankSpace
open QIT Matrix

def alternatingMap : (Tri → ℂ) →ₗ[ℂ] CMatrix Tri where
  toFun z := skew (-z 2) (z 0) (z 1)
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew,add_comm]
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew]

theorem alternating_onto (H : CMatrix Tri) (hh : Hᵀ = -H) :
    ∃ z : Tri → ℂ, alternatingMap z = H := by
  refine ⟨![H 1 2,H 2 0,H 0 1],?_⟩
  have hs (i j : Tri) : H j i = -H i j := congrArg (fun M : CMatrix Tri => M i j) hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alternatingMap,skew,hs 0 1,hs 0 2,hs 1 2,skew_zero hh]

set_option maxHeartbeats 1000000 in
theorem alternating_relation (u z : Tri → ℂ) (h : u ⬝ᵥ z = 0) (i j k : Tri) :
    u i * alternatingMap z j k =
      u j * alternatingMap z i k - alternatingMap z i j * u k := by
  simp [dotProduct,Tri,Fin.sum_univ_succ] at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [alternatingMap,skew] <;> first | ring1 | linear_combination h | linear_combination -h

theorem annihilator_vector (S : Submodule ℂ (Tri → ℂ)) {v : Tri → ℂ} (hv : v ∉ S) :
    ∃ (u : Tri → ℂ) (i : Tri), u i ≠ 0 ∧ ∀ z ∈ S, u ⬝ᵥ z = 0 := by
  obtain ⟨f,hfx,hf⟩ := Submodule.exists_le_ker_of_notMem hv
  let u : Tri → ℂ := fun i => f (Pi.single i 1)
  have he (z : Tri → ℂ) : u ⬝ᵥ z = f z := by
    conv_rhs => rw [pi_eq_sum_univ' z,map_sum]
    simp [dotProduct,u,mul_comm]
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hh
    apply hfx
    rw [← he,show u = 0 from funext hh,zero_dotProduct]
  exact ⟨u,i,hi,fun z hz => (he z).trans (hf hz)⟩

theorem proper_alternating (S : Submodule ℂ (Tri → ℂ)) {v : Tri → ℂ} (hv : v ∉ S) :
    ∃ u : Tri → ℂ, ∀ z ∈ S, ∃ w : Tri → ℂ,
      alternatingMap z = vecMulVec u w + vecMulVec (-w) u := by
  obtain ⟨u,i,hi,hu⟩ := annihilator_vector S hv
  refine ⟨u,fun z hz => ⟨fun j => alternatingMap z i j / u i,?_⟩⟩
  ext j k
  simp only [Matrix.add_apply,vecMulVec_apply,Pi.neg_apply]
  field_simp
  linear_combination alternating_relation u z (hu z hz) i j k

variable {B E : Type}

def alternatingImage (P : Matrix B Tri ℂ) (Q : Matrix E Tri ℂ) :
    (Tri → ℂ) →ₗ[ℂ] Matrix B E ℂ where
  toFun z := P * alternatingMap z * Qᵀ
  map_add' _ _ := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

/-- If a single alternating matrix is missing, the image is supported
on one row and one column in suitable local coordinates. -/
theorem proper_image_cross (K : Submodule ℂ (B × E → ℂ))
    (P : Matrix B Tri ℂ) (Q : Matrix E Tri ℂ)
    (he : ∀ x : K, ∃ z, supportMatrix K x = alternatingImage P Q z)
    {v : Tri → ℂ} (hv : alternatingImage P Q v ∉ (supportMatrix K).range) :
    Cross (supportMatrix K) := by
  let S := (supportMatrix K).range.comap (alternatingImage P Q)
  obtain ⟨u,hu⟩ := proper_alternating S (v := v) hv
  refine ⟨P *ᵥ u,u ᵥ* Qᵀ,fun x => ?_⟩
  obtain ⟨z,hz⟩ := he x
  have hmem : z ∈ S := ⟨x,hz⟩
  obtain ⟨w,hw⟩ := hu z hmem
  refine ⟨P *ᵥ (-w), w ᵥ* Qᵀ,?_⟩
  intro i j
  rw [hz]
  change (P * alternatingMap z * Qᵀ) i j = _
  rw [hw,Matrix.mul_add,Matrix.add_mul,mul_vecMulVec,mul_vecMulVec,
    vecMulVec_mul,vecMulVec_mul]
  rfl

end StrongAdditivity.RankSpace
