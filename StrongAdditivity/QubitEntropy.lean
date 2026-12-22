import StrongAdditivity.LogGradient
import StrongAdditivity.TraceDerivative

/-! # The spectral trace and its derivative in Bloch coordinates -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def entropySum (A : Q) := phi (hi A) + phi (lo A)

theorem continuous_rad : Continuous rad := by
  unfold rad off diff
  fun_prop

theorem continuous_hi : Continuous hi :=
  (continuous_fst.add continuous_rad).div_const 2

theorem continuous_lo : Continuous lo :=
  (continuous_fst.sub continuous_rad).div_const 2

theorem continuous_entropySum : Continuous entropySum := by
  have hc : Continuous phi := Real.continuous_mul_log
  exact (hc.comp continuous_hi).add (hc.comp continuous_lo)

variable {F : ℝ → Q} {V : Q} {t : ℝ}

theorem Moves.entropy (h : Moves F V t) (ha : Reg (F t)) :
    HasDerivAt (fun s => entropySum (F s)) (Bloch.pair (Bloch.grad (F t)) V) t := by
  rw [pair_grad]
  exact ((deriv_phi ha.upper).comp t (h.hi ha.rad_pos)).add
    ((deriv_phi ha.pos).comp t (h.lo ha.rad_pos))

theorem pair_symm (A B : Q) : pair A B = pair B A := by
  rw [pair,pair,dot,dot]
  ring

theorem pair_sum (A B H : Q) : pair H (A+B) = pair H A + pair H B := by
  rw [pair,pair,pair]
  simp only [dot,massQ,off,diff,Prod.fst_add,Prod.snd_add]
  ring

theorem pair_zero (A : Q) : pair A 0 = 0 := by simp [pair,dot,massQ,off,diff]
theorem pair_ax (A : Q) (v : ℝ) : pair A (0,v,0) = off A * v := by
  simp [pair,dot,massQ,off,diff]

theorem second_entropy {G : ℝ → Q} {U : Q} (h : Moves F (G t) t) (g : Moves G U t)
    (ha : Reg (F t)) :
    HasDerivAt (fun s => pair (grad (F s)) (G s))
      (curvature (F t) (G t) + pair (grad (F t)) U) t := by
  have he := (h.grad ha).pair g
  rw [pair_symm (response _ _) (G t),response_eval ha] at he
  exact he

end StrongAdditivity.Bloch
