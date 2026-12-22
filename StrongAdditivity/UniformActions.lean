import StrongAdditivity.LinkActions

/-! # Common polynomial bounds and uniform rapid decay -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

variable {α : ℕ → Type}

def Rapid (s : DecayScale) (f : (j : ℕ) → α j → ℝ) :=
  ∀ k : ℕ, ∀ᶠ j in atTop, ∀ a, |f j a| ≤ s.x j ^ k

def PolynomialBound (s : DecayScale) (f : (j : ℕ) → α j → ℝ) :=
  ∃ k : ℕ, ∀ᶠ j in atTop, ∀ a, |f j a| ≤ (s.x j ^ k)⁻¹

theorem rapid_of_choices {s : DecayScale} {f : (j : ℕ) → α j → ℝ}
    (h : ∀ g : (j : ℕ) → Option (α j), s.Fast fun j => (g j).elim 0 (f j)) : Rapid s f := by
  classical
  intro k
  have he (j : ℕ) : ∃ u : Option (α j),
      |u.elim 0 (f j)| ≤ s.x j ^ k → ∀ a, |f j a| ≤ s.x j ^ k := by
    by_cases hj : ∀ a, |f j a| ≤ s.x j ^ k
    · exact ⟨none,fun _ => hj⟩
    push Not at hj
    obtain ⟨a,ha⟩ := hj
    exact ⟨some a,fun hu => (ha.not_ge hu).elim⟩
  choose g hg using he
  exact (h g k).mono fun j hj => hg j hj

abbrev ActionField (w : u.Samples K C) (α : ℕ → Type) :=
  (j : ℕ) → α j → I → CMatrix (w.Sizes j)

def chooseAction (N : w.ActionField α) (g : (j : ℕ) → Option (α j)) : w.Operators :=
  fun i j => (g j).elim 0 fun a => N j a i

structure UniformActions (w : u.Samples K C) (N W : w.ActionField α) : Prop where
  row : ∀ j a i, N j a (u.row.mate i) = N j a i
  col : ∀ j a i, W j a (u.col.mate i) = W j a i
  left : ∀ i, PolynomialBound w.scale (fun j a => ‖N j a i‖)
  right : ∀ i, PolynomialBound w.scale (fun j a => ‖W j a i‖)
  relative : ∀ i, PolynomialBound w.scale (fun j a =>
    ‖(leftRoot (w.block i j))⁻¹ * N j a i * leftRoot (w.block i j)‖)
  agree : ∀ i, Rapid w.scale (fun j a => HS (N j a i * w.block i j - w.block i j * W j a i))

variable {N W : w.ActionField α}

theorem choose_poly (N : w.ActionField α) (i : I)
    (he : PolynomialBound w.scale (fun j a => ‖N j a i‖)) (g : (j : ℕ) → Option (α j)) :
    w.scale.Poly (chooseAction N g i) := by
  obtain ⟨k,hk⟩ := he
  refine ⟨k,?_⟩
  filter_upwards [hk] with j hj
  simp only [chooseAction]
  cases g j with
  | none => simpa using inv_nonneg.mpr (pow_nonneg (w.scale.pos j).le k)
  | some a => exact hj a

theorem UniformActions.choose (h : w.UniformActions N W) (g : (j : ℕ) → Option (α j)) :
    w.LinkActions (chooseAction N g) (chooseAction W g) where
  row i := by funext j; simp only [chooseAction,h.row]
  col i := by funext j; simp only [chooseAction,h.col]
  left i := choose_poly N i (h.left i) g
  right i := choose_poly W i (h.right i) g
  relative i := by
    obtain ⟨k,hk⟩ := h.relative i
    refine ⟨k,?_⟩
    filter_upwards [hk] with j hj
    simp only [Pi.mul_apply,chooseAction]
    cases g j with
    | none => simpa using inv_nonneg.mpr (pow_nonneg (w.scale.pos j).le k)
    | some a => exact hj a
  agree i := by
    intro k
    filter_upwards [h.agree i k] with j hj
    simp only [Pi.sub_apply,Pi.mul_apply,chooseAction]
    cases g j with
    | none => simpa using pow_nonneg (w.scale.pos j).le k
    | some a => exact hj a

end StrongAdditivity.Regulation.Samples
