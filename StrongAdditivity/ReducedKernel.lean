import StrongAdditivity.ReducedSpace

/-! # The common-kernel description of a reduced matrix space -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I J T : Type} [Fintype I] [Fintype J]

theorem ranges_transpose_iff (M : T → Matrix I J ℂ) :
    FullRange (fun z => (M z)ᵀ) ↔ ∀ v : J → ℂ, (∀ z, M z *ᵥ v = 0) → v = 0 := by
  classical
  constructor
  · intro h v hv
    let S : Submodule ℂ (J → ℂ) :=
      { carrier := {u | v ⬝ᵥ u = 0}
        zero_mem' := dotProduct_zero _
        add_mem' := fun {x y} hx hy => by
          change v ⬝ᵥ (x+y) = 0
          rw [dotProduct_add,show v ⬝ᵥ x = 0 from hx,show v ⬝ᵥ y = 0 from hy,zero_add]
        smul_mem' := fun a x hx => by
          change v ⬝ᵥ (a • x) = 0
          rw [dotProduct_smul,show v ⬝ᵥ x = 0 from hx,smul_zero] }
    have he : S = ⊤ := by
      apply h
      rintro z _ ⟨y,rfl⟩
      change v ⬝ᵥ ((M z)ᵀ *ᵥ y) = 0
      rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,hv,zero_dotProduct]
    funext i
    have hh : Pi.single i (1 : ℂ) ∈ S := by rw [he]; exact Submodule.mem_top
    change v ⬝ᵥ Pi.single i 1 = 0 at hh
    simpa [dotProduct,Pi.single_apply,mul_ite] using hh
  · intro h S hs
    apply top_unique
    intro w _
    by_contra hw
    obtain ⟨f,hfw,hf⟩ := Submodule.exists_le_ker_of_notMem hw
    let v := fun j => f (Pi.single j 1)
    have he (y : J → ℂ) : v ⬝ᵥ y = f y := by
      conv_rhs => rw [pi_eq_sum_univ' y,map_sum]
      simp [dotProduct,v,mul_comm]
    have hz : v = 0 := by
      apply h
      intro z
      funext i
      have hh : (M z)ᵀ *ᵥ Pi.single i 1 ∈ S := hs z ⟨Pi.single i 1,rfl⟩
      have ha : f ((M z)ᵀ *ᵥ Pi.single i 1) = 0 := hf hh
      rw [← he,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose] at ha
      simpa [dotProduct,Pi.single_apply,mul_ite] using ha
    apply hfw
    rw [← he,hz,zero_dotProduct]

theorem reduced_iff_kernel (K : Submodule ℂ (I × J → ℂ)) :
    Reduced K ↔ FullRange (supportMatrix K) ∧
      ∀ v : J → ℂ, (∀ z, supportMatrix K z *ᵥ v = 0) → v = 0 := by
  rw [Reduced,ranges_transpose_iff]

end StrongAdditivity
