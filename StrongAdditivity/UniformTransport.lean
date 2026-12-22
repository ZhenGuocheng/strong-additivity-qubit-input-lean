import StrongAdditivity.UniformActions
import StrongAdditivity.ModularTransport

/-! # Lemma S5 for both orientations and uniform families of actions -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Filter Frequency
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {α : ℕ → Type}

def transportAt (w : u.Samples K C) (m : LinkKind) (i : I)
    (j : ℕ) (N : I → CMatrix (w.Sizes j)) (t : ℝ) :=
  let k := neighbor u m i
  let P := power (rowG (w j).Y k) t * w.connector m k i j * power (rowG (w j).Y i) (-t)
  HS ((N k * P - P * N i) * CFC.sqrt (rowG (w j).Y i))

variable [Nonempty I] [DecidableEq I] [DecidableEq E]
    {N W : w.ActionField α} {b : ℝ}

/-- Uniformity simultaneously over actions and over every real frequency in the interval. -/
theorem UniformActions.transport (ha : w.UniformActions N W) (h : w.Hypotheses)
    (m : LinkKind) (i : I) (hb : 0 ≤ b) :
    Rapid (α := fun j => α j × {t : ℝ // |t| ≤ b}) w.scale
      (fun j p => w.transportAt m i j (N j p.1) p.2.val) := by
  apply rapid_of_choices
  intro g
  let a : (j : ℕ) → Option (α j) := fun j => (g j).map Prod.fst
  let τ : ℕ → ℝ := fun j => (g j).elim 0 fun p => p.2.val
  have ht : ∀ j, |τ j| ≤ b := by
    intro j
    unfold τ
    cases g j with
    | none => simpa using hb
    | some p => exact p.2.property
  have he := (ha.choose a).transport h m i ht
  convert he using 1
  funext j
  simp only [transportError,chooseAction,a,τ,propagator_eq]
  cases g j with
  | none => simp
  | some p => rfl

theorem uniform_transport {L R : w.Operators} (ha : w.LinkActions L R)
    (h : w.Hypotheses) (hb : 0 ≤ b) (q : ℕ) :
    ∀ᶠ j in atTop, ∀ m i t, |t| ≤ b →
      w.transportAt m i j (fun e => L e j) t ≤ w.scale.x j ^ q := by
  have h₁ : w.UniformActions (α := fun _ => Unit)
      (fun j _ i => L i j) (fun j _ i => R i j) := by
    refine ⟨fun j _ i => congrFun (ha.row i) j,fun j _ i => congrFun (ha.col i) j,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨k,hk⟩ := ha.left i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · intro i
      obtain ⟨k,hk⟩ := ha.right i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · intro i
      obtain ⟨k,hk⟩ := ha.relative i
      exact ⟨k,hk.mono fun j hj _ => hj⟩
    · exact fun i k => (ha.agree i k).mono fun j hj _ => hj
  apply eventually_all.mpr
  intro m
  apply eventually_all.mpr
  intro i
  filter_upwards [h₁.transport h m i hb q] with j hj
  exact fun t ht => (le_abs_self _).trans (hj ((),⟨t,ht⟩))

end StrongAdditivity.Regulation.Samples
