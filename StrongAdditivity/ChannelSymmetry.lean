import StrongAdditivity.Parallel
import StrongAdditivity.Relabel

/-! # Exact relabelings of product channels -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F G H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

def relabelMap (e : A ≃ B) : MatrixMap A B where
  toFun M := M.submatrix e.symm e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_prod (X : CMatrix A) (Y : CMatrix B) (e : A ≃ C) (f : B ≃ D) :
    relabelMap (e.prodCongr f) (X.kronecker Y) =
      (relabelMap e X).kronecker (relabelMap f Y) := rfl

theorem relabel_swap (X : CMatrix A) (Y : CMatrix B) :
    relabelMap (Equiv.prodComm A B) (X.kronecker Y) = Y.kronecker X := by
  ext i j
  exact mul_comm (X i.2 j.2) (Y i.1 j.1)

theorem relabel_assoc (X : CMatrix A) (Y : CMatrix B) (Z : CMatrix C) :
    relabelMap (Equiv.prodAssoc A B C) ((X.kronecker Y).kronecker Z) =
      X.kronecker (Y.kronecker Z) := by
  ext i j
  exact mul_assoc (X i.1 j.1) (Y i.2.1 j.2.1) (Z i.2.2 j.2.2)

/-- A commuting square on arbitrary matrices, with input and output labels
related by the specified equivalences. -/
def SameChannel (Φ : Channel A B) (Ψ : Channel C D) (e : A ≃ C) (f : B ≃ D) : Prop :=
  ∀ X : CMatrix A, relabelMap f (Φ.map X) = Ψ.map (relabelMap e X)

theorem SameChannel.applyState {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    (h : SameChannel Φ Ψ e f) (ρ : State A) :
    (Φ.applyState ρ).reindex f = Ψ.applyState (ρ.reindex e) := State.ext (h ρ.matrix)

theorem SameChannel.symm {Φ : Channel A B} {Ψ : Channel C D} {e : A ≃ C} {f : B ≃ D}
    (h : SameChannel Φ Ψ e f) : SameChannel Ψ Φ e.symm f.symm := by
  have hc {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (l : I ≃ J) (X : CMatrix I) : relabelMap l.symm (relabelMap l X) = X := by
    ext i j
    change X (l.symm (l i)) (l.symm (l j)) = X i j
    simp
  intro Y
  have hh := h (relabelMap e.symm Y)
  rw [show relabelMap e (relabelMap e.symm Y) = Y from hc e.symm Y] at hh
  rw [← hh, hc]

theorem same_prod_comm (Φ : Channel A B) (Ψ : Channel C D) :
    SameChannel (Φ.prod Ψ) (Ψ.prod Φ) (Equiv.prodComm A C) (Equiv.prodComm B D) := by
  suffices h : (relabelMap (Equiv.prodComm B D)).comp (Φ.prod Ψ).map =
      (Ψ.prod Φ).map.comp (relabelMap (Equiv.prodComm A C)) from
    fun X => DFunLike.congr_fun h X
  apply map_ext_prod
  intro X Y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Channel.prod_map_kronecker,
    relabel_swap, relabel_swap, Channel.prod_map_kronecker]

theorem map_ext_units {P Q : MatrixMap A B}
    (h : ∀ i j : A, P (Matrix.single i j 1) = Q (Matrix.single i j 1)) : P = Q := by
  apply LinearMap.ext
  intro M
  rw [MatrixMap.map_eq_sum_single P M, MatrixMap.map_eq_sum_single Q M]
  simp_rw [h]

theorem same_prod_assoc (Φ : Channel A B) (Ψ : Channel C D) (Θ : Channel E F) :
    SameChannel ((Φ.prod Ψ).prod Θ) (Φ.prod (Ψ.prod Θ))
      (Equiv.prodAssoc A C E) (Equiv.prodAssoc B D F) := by
  suffices h : (relabelMap (Equiv.prodAssoc B D F)).comp ((Φ.prod Ψ).prod Θ).map =
      (Φ.prod (Ψ.prod Θ)).map.comp (relabelMap (Equiv.prodAssoc A C E)) from
    fun X => DFunLike.congr_fun h X
  apply map_ext_units
  rintro ⟨⟨a, c⟩, i⟩ ⟨⟨a', c'⟩, i'⟩
  rw [single_prod_eq_kronecker_single, single_prod_eq_kronecker_single, LinearMap.comp_apply, LinearMap.comp_apply, Channel.prod_map_kronecker,
    Channel.prod_map_kronecker, relabel_assoc, relabel_assoc, Channel.prod_map_kronecker,
    Channel.prod_map_kronecker]

theorem channel_flip (Φ : Channel A B) (Ψ : Channel C D) (ρ : State (A × C)) :
    flip ((Φ.prod Ψ).applyState ρ) = (Ψ.prod Φ).applyState (flip ρ) :=
  (same_prod_comm Φ Ψ).applyState ρ

theorem apply_prod_comp (Φ : Channel A B) (Ψ : Channel C D) (N : Channel E A)
    (M : Channel F C) (τ : State (E × F)) :
    ((Φ.comp N).prod (Ψ.comp M)).applyState τ =
      (Φ.prod Ψ).applyState ((N.prod M).applyState τ) :=
  State.ext (MatrixMap.kron_comp_apply_general Φ.map Ψ.map N.map M.map τ.matrix).symm

end StrongAdditivity
