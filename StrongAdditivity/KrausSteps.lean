import StrongAdditivity.LocalSteering

/-! # Kraus representation of a local step with classical outcome -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The outcomes are refined down to one Kraus operator per label.
Extra labels of zero probability allow the local operation to be
trace preserving on the whole input space. -/
def KrausStep (x : PureVector (C × B)) (w : Law I) (y : I → PureVector (A × B)) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (K : I ⊕ R → Matrix A C ℂ),
    (∑ i, (K i)ᴴ * K i) = 1 ∧
    ∀ i a b, (∑ c, K i a c * x.amp (c,b)) = tagAmp R w y (i,a,b)

def bundle (K : I → Matrix A C ℂ) : Matrix (I × A) C ℂ :=
  Matrix.of fun p c => K p.1 p.2 c

omit [DecidableEq I] [DecidableEq A] [Fintype C] [DecidableEq C] in
theorem bundle_gram (K : I → Matrix A C ℂ) :
    (bundle K)ᴴ * bundle K = ∑ i, (K i)ᴴ * K i := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,bundle,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]

theorem steers_kraus_iff (x : PureVector (C × B)) (w : Law I) (y : I → PureVector (A × B)) :
    Steers x w y ↔ KrausStep x w y := by
  constructor
  · rintro ⟨V,h⟩
    let K (i : I ⊕ C) := Matrix.of fun a c => V.matrix (i,a) c
    refine ⟨C,inferInstance,inferInstance,K,(bundle_gram K).symm.trans V.isometry,?_⟩
    exact fun i a b => congrArg (fun z => z.amp ((i,a),b)) h.symm
  rintro ⟨R,hR,hD,K,hk,hy⟩
  let V : ReferenceIsometry C ((I ⊕ R) × A) := ⟨bundle K,(bundle_gram K).trans hk⟩
  have he : V.applyPureVector x = post R w y := by
    apply PureVector.ext_amp
    funext p
    exact hy p.1.1 p.1.2 p.2
  rw [steers_iff,← post_remote R w y,← he]
  exact State.ext (V.applyPureVector_purifies (Ψ := x) (ρ := x.state.marginalB) rfl)

theorem steers_of_kraus (x : PureVector (C × B)) (w : Law I) (y : I → PureVector (A × B))
    (K : I → Matrix A C ℂ) (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hy : ∀ i a b, (∑ c, K i a c * x.amp (c,b)) = weighted w y i (a,b)) :
    Steers x w y := by
  rw [steers_kraus_iff]
  refine ⟨Empty,inferInstance,inferInstance,Sum.elim K Empty.elim,?_,?_⟩
  · simpa [Fintype.sum_sum_type] using hk
  rintro (i|i) a b
  · exact hy i a b
  exact Empty.elim i

end Preparation

end StrongAdditivity
