import StrongAdditivity.GapCalculus
import StrongAdditivity.KappaBounds
import StrongAdditivity.ImplicitScalar

/-! # Local smoothness of the off-diagonal logarithmic equation -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Topology Filter

theorem kappa_smooth {A : Q} (ha : Reg A) : ContDiffAt ℝ 1 kappa A := by
  have h0 : ContDiffAt ℝ 1 (fun x : Q => x) A := contDiffAt_id
  have hm : ContDiffAt ℝ 1 massQ A := h0.fst
  have hx : ContDiffAt ℝ 1 off A := h0.snd.fst
  have hz : ContDiffAt ℝ 1 diff A := h0.snd.snd
  have hr : ContDiffAt ℝ 1 rad A := by
    apply ((hx.pow 2).add (hz.pow 2)).sqrt
    rw [← rad_sq]
    exact pow_ne_zero _ ha.rad_pos.ne'
  have hu : ContDiffAt ℝ 1 hi A := (hm.add hr).div_const _
  have hl : ContDiffAt ℝ 1 lo A := (hm.sub hr).div_const _
  rw [show kappa = fun M => off M / rad M * ((log (hi M)-log (lo M))/2)
    from funext kappa_eq]
  exact (hx.div hr ha.rad_pos.ne').mul (((hu.log ha.upper.ne').sub
    (hl.log ha.pos.ne')).div_const _)

def line (D E : Data) (s : ℝ) := D + s • E
def equation (D E : Data) (d : ℝ) (p : ℝ × ℝ) :=
  gap (visible (line D E p.1).1 d) (line D E p.1).2 p.2

theorem line_path (D E : Data) (s : ℝ) : Path (line D E) E s := by
  constructor
  · constructor
    intro i
    simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (E.1 i)).const_add (D.1 i))
  · intro i
    simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (E.2 i)).const_add (D.2 i))

theorem cont_line (D E : Data) : Continuous (line D E) := by unfold line; fun_prop

variable {D E : Data} {s t d : ℝ}

theorem smooth_equation (hp : pos (line D E s).1) (hd : 0 < d)
    (ht : Reg (aux (line D E s).2 t)) :
    ContDiffAt ℝ 1 (equation D E d) (s,t) := by
  have h0 : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => x) (s,t) := contDiffAt_id
  have h1 (i : Fin 2 × Fin 2) :
      ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (line D E x.1).1 i) (s,t) :=
    contDiffAt_const.add (h0.fst.mul contDiffAt_const)
  have h2 (i : Fin 2) :
      ContDiffAt ℝ 1 (fun x : ℝ × ℝ => (line D E x.1).2 i) (s,t) :=
    contDiffAt_const.add (h0.fst.mul contDiffAt_const)
  have h3 (i : Fin 2) : ContDiffAt ℝ 1
      (fun x : ℝ × ℝ => col (line D E x.1).1 i) (s,t) := by
    have hu := h1 (0,i)
    have hl := h1 (1,i)
    exact (hu.add hl).prodMk (((contDiffAt_const.mul (hu.sqrt (hp (0,i)).ne')).mul
      (hl.sqrt (hp (1,i)).ne')).prodMk (hu.sub hl))
  have hv : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => visible (line D E x.1).1 d) (s,t) :=
    ((h3 0).add (h3 1)).add contDiffAt_const
  have ha : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => aux (line D E x.1).2 x.2) (s,t) :=
    ((h2 0).add (h2 1)).prodMk (h0.snd.prodMk ((h2 0).sub (h2 1)))
  have hr := visible_reg hp hd
  have hw := ht.add hr.2.le hr.1.le
  exact ((kappa_smooth hw).comp (s,t) (ha.add hv)).sub ((kappa_smooth ht).comp (s,t) ha)

end StrongAdditivity.Bloch
