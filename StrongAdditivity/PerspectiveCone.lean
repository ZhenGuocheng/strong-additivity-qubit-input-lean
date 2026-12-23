import StrongAdditivity.SupportingCone

/-! # The homogeneous epigraph of a convex set -/

noncomputable section
namespace StrongAdditivity

open Set

variable {X E : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    {s : Set (E × ℝ)}

/-- A homogeneous epigraph, pulled back by a linear map on the first factor. -/
def perspective (P : X →ₗ[ℝ] E) (hs : Convex ℝ s) (hn : s.Nonempty) :
    PointedCone ℝ (X × ℝ) where
  carrier := {z | ∃ (t : ℝ) (p : E × ℝ), 0 ≤ t ∧ p ∈ s ∧
    P z.1 = t • p.1 ∧ t * p.2 ≤ z.2}
  zero_mem' := by
    obtain ⟨p,hp⟩ := hn
    exact ⟨0,p,le_rfl,hp,by simp,by simp⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ ⟨x,a⟩ ⟨t,p,ht,hp,hx,ha⟩
    change P x = t • p.1 at hx
    change t * p.2 ≤ a at ha
    refine ⟨r*t,p,mul_nonneg hr ht,hp,?_,?_⟩
    · change P (r • x) = _
      rw [map_smul,hx,smul_smul]
    · change r*t*p.2 ≤ r*a
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ha hr
  add_mem' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨t,p,ht,hp,hx,ha⟩ ⟨v,q,hv,hq,hy,hb⟩
    change P x = t • p.1 at hx
    change P y = v • q.1 at hy
    change t*p.2 ≤ a at ha
    change v*q.2 ≤ b at hb
    rcases (add_nonneg ht hv).eq_or_lt with he|he
    · have ht' : t = 0 := by linarith
      have hv' : v = 0 := by linarith
      subst t; subst v
      simp only [zero_smul,zero_mul] at hx hy ha hb
      exact ⟨0,p,le_rfl,hp,by simp [hx,hy],by simpa using add_nonneg ha hb⟩
    let m := (t/(t+v)) • p + (v/(t+v)) • q
    have hm : m ∈ s := hs hp hq (div_nonneg ht he.le) (div_nonneg hv he.le)
      (by rw [← add_div,div_self he.ne'])
    have hh : (t+v) • m = t • p + v • q := by
      unfold m
      rw [smul_add,smul_smul,smul_smul,
        mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne']
    refine ⟨t+v,m,he.le,hm,?_,?_⟩
    · change P (x+y) = _
      rw [map_add,hx,hy]
      exact (congrArg Prod.fst hh).symm
    · exact le_trans (congrArg Prod.snd hh).le (add_le_add ha hb)

end StrongAdditivity
