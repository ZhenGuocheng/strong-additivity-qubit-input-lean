import StrongAdditivity.Regulation
import StrongAdditivity.PhaseTuple

/-! # A compact constraint compatible with both phase variations -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder

variable {I D F B E : Type} [Fintype I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] {δ c : ℝ} {Y : I → Matrix D F ℂ}

def GramFloor (δ : ℝ) (Y : I → Matrix D F ℂ) :=
  ∀ i, δ • (1 : CMatrix D) ≤ Y i * (Y i)ᴴ ∧ δ • (1 : CMatrix F) ≤ (Y i)ᴴ * Y i

def gramDomain (I D F : Type) [Fintype I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] (δ : ℝ) :=
  {Y : I → Matrix D F ℂ | tupleMass Y ≤ 2 ∧ GramFloor δ Y}

omit [Fintype I] in
theorem GramFloor.adj (h : GramFloor δ Y) : GramFloor δ (adjBlocks Y) := by
  intro i
  simp only [adjBlocks,Matrix.conjTranspose_conjTranspose]
  exact (h i).symm

omit [Fintype I] in
theorem GramFloor.phase [DecidableEq I] (h : GramFloor δ Y) (hδ : 0 < δ)
    (i : I) {P : CMatrix F} (hp : P.IsHermitian) (t : ℝ) :
    GramFloor δ (vary Y i P t) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [vary_same,phase_left _ hp]
    exact ⟨(h i).1.trans (le_add_of_nonneg_right (smul_nonneg (sq_nonneg t)
      (posSemidef_self_mul_conjTranspose _).nonneg)),phase_preserves _ hδ.le (h i).2 hp t⟩
  rw [vary_other Y i P t hj]
  exact h j

omit [DecidableEq D] [DecidableEq F] in
theorem mass_phase_small [DecidableEq I] (hm : tupleMass Y < 2) (i : I)
    {P : CMatrix F} (hp : P.IsHermitian) :
    ∀ᶠ t in 𝓝 (0 : ℝ), tupleMass (vary Y i P t) ≤ 2 := by
  have hc : Continuous (fun t : ℝ => tupleMass (vary Y i P t)) := by
    simp_rw [mass_vary Y i hp]
    fun_prop
  exact (hc.tendsto 0).eventually (p := fun x => x ≤ 2) (ge_mem_nhds (by simpa using hm))

namespace Regulation

variable [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {N : ℕ} {K : I → Matrix B E ℂ} {C : CMatrix I}

structure Peak (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) (c : ℝ)
    (N : ℕ) (δ : ℝ) (Y : I → Matrix D F ℂ) : Prop where
  pos : 0 < δ
  lower : GramFloor δ Y
  interior : tupleMass Y < 2
  best : ∀ Z ∈ gramDomain I D F δ, u.adjusted K C c N Z ≤ u.adjusted K C c N Y

theorem Peak.adj (h : u.Peak K C c N δ Y) :
    u.swap.Peak (adjBlocks K) Cᵀ c N δ (adjBlocks Y) := by
  refine ⟨h.pos,h.lower.adj,by rw [tupleMass_adj]; exact h.interior,?_⟩
  intro Z hz
  rw [adjusted_adj, ← adjBlocks_adj Z, adjusted_adj]
  exact h.best (adjBlocks Z) ⟨by rw [tupleMass_adj]; exact hz.1, GramFloor.adj hz.2⟩

omit [DecidableEq E] in
theorem Peak.variation [DecidableEq I] (h : u.Peak K C c N δ Y) (i : I)
    {P : CMatrix F} (hp : P.IsHermitian) :
    ∀ᶠ t in 𝓝 (0 : ℝ), u.score K C N (vary Y i P t) -
      t^2 * ((c+2) * phaseMass Y i P) ≤ u.score K C N Y := by
  filter_upwards [mass_phase_small h.interior i hp] with t ht
  have hh := h.best (vary Y i P t) ⟨ht,h.lower.phase h.pos i hp t⟩
  have h₀ : 0 ≤ t^2*phaseMass Y i P :=
    mul_nonneg (sq_nonneg t) (phaseMass_nonneg Y i hp)
  have hd : tupleMass (vary Y i P t) + tupleMass Y - 2 ≤ 2 := by linarith [h.interior]
  have hl := mul_le_mul_of_nonneg_right hd h₀
  rw [adjusted,adjusted,mass_vary Y i hp] at hh
  rw [mass_vary Y i hp] at hl
  linarith only [hh,hl]

end Regulation
end StrongAdditivity
