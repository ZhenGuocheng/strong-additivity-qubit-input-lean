import StrongAdditivity.ExponentialStep

/-! # Exponential transport of a right action with a left weight -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {L R H : SeqMat A}

theorem LogBound.comm_weighted (h : LogBound s L) (hr : s.Poly R)
    (hh : s.Near (H * L) (L * H)) (hc : s.Near (H * (L*R)) (H * (R*L))) :
    s.Near (H * (expStep L * R)) (H * (R * expStep L)) := by
  have hm : s.Near (L * (H*R)) (H*R*L) := by
    rw [← mul_assoc,mul_assoc H R]
    exact (hh.symm.right hr).trans (by rw [mul_assoc]; exact hc)
  have he := h.comm hm
  have he' := (h.comm hh.symm).symm.right hr
  rw [← mul_assoc,← mul_assoc H R]
  refine he'.trans ?_
  rw [mul_assoc]
  exact he

theorem LogBound.comm_on_right (h : LogBound s L) (hm : s.Poly R)
    (hh : s.Near (H * L) (L * H)) (hc : s.Near (L*R*H) (R*L*H)) :
    s.Near (expStep L * R * H) (R * expStep L * H) := by
  have he : s.Near (L * (R*H)) (R*H*L) := by
    rw [← mul_assoc]
    refine hc.trans ?_
    rw [mul_assoc,mul_assoc]
    exact hh.symm.left hm
  have hb := h.comm he
  rw [mul_assoc,mul_assoc]
  refine hb.trans ?_
  rw [mul_assoc]
  exact (h.comm hh.symm).symm.left hm

end StrongAdditivity
