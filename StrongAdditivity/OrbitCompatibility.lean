import StrongAdditivity.Orbits
import StrongAdditivity.TransportRules

/-! # One orientation of each of the links suffices -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o a b d e f : I} {T : w.Family}

theorem compatible2 (p : PairOrbit u.row u.col o a)
    (h₀ : ((w.rowBridge o a p.r₀).push (T o)).Same (T a))
    (h₁ : ((w.colBridge a o p.c₁).push (T a)).Same (T o)) :
    w.Compatible T := by
  apply compatible_of_push
  · intro i k h
    rcases p.covers i with rfl|rfl
    · have he := h.symm.trans p.r₀
      revert h
      rw [he]
      intro h
      exact h₀
    · have he := h.symm.trans ((u.row.mate_eq).mpr p.r₀.symm)
      revert h
      rw [he]
      intro h
      exact reverse_row (T := T) h₀
  · intro i k h
    rcases p.covers i with rfl|rfl
    · have he := h.symm.trans ((u.col.mate_eq).mpr p.c₁.symm)
      revert h
      rw [he]
      intro h
      exact reverse_col (T := T) h₁
    · have he := h.symm.trans p.c₁
      revert h
      rw [he]
      intro h
      exact h₁

theorem compatible6 (p : HexOrbit u.row u.col o a b d e f)
    (h₀ : ((w.rowBridge o a p.r₀).push (T o)).Same (T a))
    (h₁ : ((w.colBridge a b p.c₁).push (T a)).Same (T b))
    (h₂ : ((w.rowBridge b d p.r₂).push (T b)).Same (T d))
    (h₃ : ((w.colBridge d e p.c₃).push (T d)).Same (T e))
    (h₄ : ((w.rowBridge e f p.r₄).push (T e)).Same (T f))
    (h₅ : ((w.colBridge f o p.c₅).push (T f)).Same (T o)) :
    w.Compatible T := by
  apply compatible_of_push
  · intro i k h
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · have he := h.symm.trans p.r₀
      revert h
      rw [he]
      intro h
      exact h₀
    · have he := h.symm.trans ((u.row.mate_eq).mpr p.r₀.symm)
      revert h
      rw [he]
      intro h
      exact reverse_row (T := T) h₀
    · have he := h.symm.trans p.r₂
      revert h
      rw [he]
      intro h
      exact h₂
    · have he := h.symm.trans ((u.row.mate_eq).mpr p.r₂.symm)
      revert h
      rw [he]
      intro h
      exact reverse_row (T := T) h₂
    · have he := h.symm.trans p.r₄
      revert h
      rw [he]
      intro h
      exact h₄
    · have he := h.symm.trans ((u.row.mate_eq).mpr p.r₄.symm)
      revert h
      rw [he]
      intro h
      exact reverse_row (T := T) h₄
  · intro i k h
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl
    · have he := h.symm.trans ((u.col.mate_eq).mpr p.c₅.symm)
      revert h
      rw [he]
      intro h
      exact reverse_col (T := T) h₅
    · have he := h.symm.trans p.c₁
      revert h
      rw [he]
      intro h
      exact h₁
    · have he := h.symm.trans ((u.col.mate_eq).mpr p.c₁.symm)
      revert h
      rw [he]
      intro h
      exact reverse_col (T := T) h₁
    · have he := h.symm.trans p.c₃
      revert h
      rw [he]
      intro h
      exact h₃
    · have he := h.symm.trans ((u.col.mate_eq).mpr p.c₃.symm)
      revert h
      rw [he]
      intro h
      exact reverse_col (T := T) h₃
    · have he := h.symm.trans p.c₅
      revert h
      rw [he]
      intro h
      exact h₅

end StrongAdditivity.Regulation.Samples
