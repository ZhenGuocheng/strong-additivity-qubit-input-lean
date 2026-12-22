import StrongAdditivity.GridGauge
import Mathlib.Tactic.FinCases

/-! # Diagonal polar factors in the two-column family -/

noncomputable section
namespace StrongAdditivity.Binary
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

structure Aligned (T : Grid A) (P : Cell → BasisU A) : Prop where
  aux : T.2.PosSemidef
  pos : ∀ p, (cell T.1 p * (P p : CMatrix A)).PosSemidef
  diag : ∀ p, ∃ d : A → ℂ, (P p : CMatrix A) = diagonal d

theorem polar_left (X : CMatrix A) :
    ∃ W : BasisU A, ((W : CMatrix A) * X).PosSemidef := by
  obtain ⟨U,h⟩ := polar_right Xᴴ
  have he : (Xᴴ * (U : CMatrix A))ᴴ = Xᴴ * (U : CMatrix A) := h.isHermitian.eq
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at he
  refine ⟨star U,?_⟩
  change ((U : CMatrix A)ᴴ * X).PosSemidef
  rwa [he]

def loopFactor (D : BasisU A) (p : Cell) : BasisU A :=
  if p = (1,1) then D else 1

theorem tree_gauge (T : Grid A) :
    ∃ (U V : Bit → BasisU A) (W : BasisU (Bit × A)) (D : BasisU A),
      let S := rotate U V W T
      S.2.PosSemidef ∧ ∀ p, (cell S.1 p * (loopFactor D p : CMatrix A)).PosSemidef := by
  obtain ⟨V₀,h₀⟩ := polar_right (cell T.1 (0,0))
  obtain ⟨V₁,h₁⟩ := polar_right (cell T.1 (0,1))
  obtain ⟨U₁,h₂⟩ := polar_left (cell T.1 (1,0) * (V₀ : CMatrix A))
  let U := fun i : Bit => if i = 0 then (1 : BasisU A) else U₁
  let V := fun i : Bit => if i = 0 then V₀ else V₁
  obtain ⟨W,hw⟩ := polar_right (onSide U * T.2)
  obtain ⟨D,hd⟩ := polar_right (cell (rotate U V W T).1 (1,1))
  refine ⟨U,V,W,D,hw,?_⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · simpa [rotate_cell,U,V,loopFactor] using h₀
  · simpa [rotate_cell,U,V,loopFactor] using h₁
  · simpa [rotate_cell,U,V,loopFactor,Matrix.mul_assoc] using h₂
  · simpa [loopFactor] using hd

def conjugate (V : BasisU A) (S : Grid A) :=
  rotate (fun _ => star V) (fun _ => V) (sideU (fun _ => V)) S

theorem align_loop (V D : BasisU A) {S : Grid A} (hs : S.2.PosSemidef)
    (hp : ∀ p, (cell S.1 p * (loopFactor D p : CMatrix A)).PosSemidef)
    {d : A → ℂ} (he : (D : CMatrix A) * (V : CMatrix A) = (V : CMatrix A) * diagonal d) :
    Aligned (conjugate V S) (loopFactor (star V * D * V)) := by
  constructor
  · let U := fun _ : Bit => V
    change (onSide (fun i => star (U i)) * S.2 * onSide U).PosSemidef
    rw [← side_adj]
    exact hs.conjTranspose_mul_mul_same _
  · intro p
    have hl : loopFactor (star V * D * V) p = star V * loopFactor D p * V := by
      unfold loopFactor
      split <;> simp
    rw [conjugate,rotate_cell,hl]
    change ((V : CMatrix A)ᴴ * cell S.1 p * (V : CMatrix A) *
      ((V : CMatrix A)ᴴ * (loopFactor D p : CMatrix A) * (V : CMatrix A))).PosSemidef
    have hu : (V : CMatrix A) * (V : CMatrix A)ᴴ = 1 := V.2.2
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : CMatrix A) (V : CMatrix A)ᴴ,hu,Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using (hp p).conjTranspose_mul_mul_same (V : CMatrix A)
  · intro p
    unfold loopFactor
    split
    · refine ⟨d,?_⟩
      change (V : CMatrix A)ᴴ * (D : CMatrix A) * (V : CMatrix A) = _
      rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,show (V : CMatrix A)ᴴ * (V : CMatrix A) = 1 from V.2.1,
        Matrix.one_mul]
    · exact ⟨fun _ => 1,by simp⟩

theorem aligned_peak {u : Price} {c : ℝ} {T : Grid A} (hT : Optimal u c T) :
    ∃ S : Grid A, ∃ P : Cell → BasisU A, size S = size T ∧ Optimal u c S ∧ Aligned S P := by
  obtain ⟨U,V,W,D,hs,hp⟩ := tree_gauge T
  obtain ⟨R,d,_,he⟩ := unitary_spectral D
  refine ⟨_,_,?_,?_,align_loop R D hs hp he⟩
  · rw [conjugate,rotate_size,rotate_size]
  · exact rotate_optimal _ _ _ _ (rotate_optimal U V W T hT)

end StrongAdditivity.Binary
