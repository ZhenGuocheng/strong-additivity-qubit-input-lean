import StrongAdditivity.BlochTable
import StrongAdditivity.BlochVelocity

/-! # Two derivatives of the square-root columns -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

theorem change_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b : ℝ) :
    changeCol p q a b = (a+b,√q*(a/√p)+√p*(b/√q),a-b) := by
  simp only [changeCol,motion,mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne',
    mul_div_cancel₀ _ (sqrt_pos.mpr hq).ne']

variable {p q : ℝ → ℝ} {a b t : ℝ}

theorem column_moves (hp : 0 < p t) (hq : 0 < q t)
    (h : HasDerivAt p a t) (g : HasDerivAt q b t) :
    Moves (fun s => column (p s) (q s)) (changeCol (p t) (q t) a b) t := by
  rw [change_eq hp hq]
  refine ⟨h.add g,?_,h.sub g⟩
  have he := ((h.sqrt hp.ne').const_mul 2).mul (g.sqrt hq.ne')
  convert! he using 1
  change √(q t)*(a/√(p t))+√(p t)*(b/√(q t)) = _
  ring

theorem off_speed (hp : 0 < p t) (hq : 0 < q t)
    (h : HasDerivAt p a t) (g : HasDerivAt q b t) :
    HasDerivAt (fun s => √(q s)*(a/√(p s))+√(p s)*(b/√(q s)))
      (-loss (p t) (q t) a b) t := by
  have h1 := h.sqrt hp.ne'
  have h2 := g.sqrt hq.ne'
  have he := (h2.mul ((hasDerivAt_const t a).div h1 (sqrt_pos.mpr hp).ne')).add
    (h1.mul ((hasDerivAt_const t b).div h2 (sqrt_pos.mpr hq).ne'))
  convert! he using 1
  simp only [loss,bend,Pi.div_apply]
  have h3 := sqrt_pos.mpr hp
  have h4 := sqrt_pos.mpr hq
  field_simp
  ring

theorem velocity_moves (hp : 0 < p t) (hq : 0 < q t)
    (h : HasDerivAt p a t) (g : HasDerivAt q b t) :
    Moves (fun s => changeCol (p s) (q s) a b) (0,-loss (p t) (q t) a b,0) t := by
  have he : ∀ᶠ s in 𝓝 t,
      changeCol (p s) (q s) a b = (a+b,√(q s)*(a/√(p s))+√(p s)*(b/√(q s)),a-b) := by
    filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds hp),
      g.continuousAt.eventually (Ioi_mem_nhds hq)] with s hs ht
    exact change_eq hs ht a b
  constructor
  · exact (hasDerivAt_const t (a+b)).congr_of_eventuallyEq
      (he.mono fun s hs => congrArg massQ hs)
  · exact (off_speed hp hq h g).congr_of_eventuallyEq
      (he.mono fun s hs => congrArg off hs)
  · exact (hasDerivAt_const t (a-b)).congr_of_eventuallyEq
      (he.mono fun s hs => congrArg diff hs)

end StrongAdditivity.Bloch
