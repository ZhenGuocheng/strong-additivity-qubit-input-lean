import StrongAdditivity.RankPlane

/-! # Explicit alternating factorization of a chart with mixed directions -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

def skew (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -a, -c; a, 0, b; c, -b, 0]

theorem skew_transpose (a b c : ℂ) : (skew a b c)ᵀ = -skew a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

def triple {I : Type} (u v w : I → ℂ) : Matrix I (Fin 3) ℂ :=
  Matrix.of fun i => ![u i, v i, w i]

variable {I J T : Type} [AddCommGroup T] [Module ℂ T]

theorem skew_entry (l m h : I → ℂ) (p q γ : J → ℂ) (a x y : ℂ) (i : I) (j : J) :
    (triple l m h * skew a x y * (triple q (-p) γ)ᵀ) i j =
      l i * (a * p j - y * γ j) + m i * (a * q j + x * γ j) + h i * (x * p j + y * q j) := by
  simp [triple, skew, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

namespace Chart

variable (R : Chart T I J)

theorem alternating_of_mixed (l m : I → ℂ) (p q : J → ℂ)
    {i : I} {j : J} {s t : T} (hn : R.x i s * R.u j t + R.y i s * R.v j t ≠ 0) :
    Alternating (R.array l m p q) := by
  obtain ⟨B⟩ := has_plane _ _ _ _ (R.orth i j) hn
  let γ := fun k => R.v k B.p
  have hv (k : J) (z : T) : R.u k z = -γ k * R.y i z ∧ R.v k z = γ k * R.x i z :=
    B.axial _ _ (R.orth i k) z
  have hg : γ j ≠ 0 := by
    intro he
    rw [(hv j t).1, (hv j t).2, he] at hn
    simp at hn
  have hu (k : I) (z : T) : R.x i z * (-R.y k z) + R.y i z * R.x k z = 0 := by
    have hh := R.orth k j z
    rw [(hv j z).1, (hv j z).2] at hh
    apply (mul_eq_zero.mp (show γ j * _ = 0 from ?_)).resolve_left hg
    linear_combination -hh
  let β := fun k => R.x k B.p
  have hx (k : I) (z : T) : R.x k z = β k * R.x i z ∧ R.y k z = β k * R.y i z := by
    have ha := B.axial (-R.y k) (R.x k) (hu k) z
    exact ⟨ha.2, by simpa [β] using ha.1⟩
  obtain ⟨u,v,hh⟩ := B.invariant R.a R.b R.c R.d (by
    intro z
    have hc := R.cubic i j z
    rw [(hv j z).1, (hv j z).2] at hc
    apply (mul_eq_zero.mp (show γ j * _ = 0 from ?_)).resolve_left hg
    linear_combination hc)
  let g := fun k => β k + l k * u + m k * v
  refine ⟨triple l m g, triple q (-p) γ, fun z => ⟨skew (R.a z - u * R.x i z)
    (R.x i z) (R.y i z), skew_transpose .., ?_⟩⟩
  ext k n
  obtain ⟨hb,hc,hd⟩ := hh z
  have hd' : R.d z = R.a z + v * R.y i z - u * R.x i z := by linear_combination hd
  rw [array, Matrix.of_apply, skew_entry, hb, hc, hd', (hv n z).1, (hv n z).2,
    (hx k z).1, (hx k z).2]
  unfold g
  ring

end Chart
end StrongAdditivity.RankSpace
