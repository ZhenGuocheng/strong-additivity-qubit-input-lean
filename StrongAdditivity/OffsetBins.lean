import StrongAdditivity.LogBin

/-! # Shifted partitions of the real line into blocks of consecutive fine bins -/

noncomputable section
namespace StrongAdditivity

def groupBin (n p : ℕ) (a : ℤ) : ℤ := (a - (p : ℤ)) / (n : ℤ)
def binStart (n p : ℕ) (k : ℤ) : ℤ := (p : ℤ) + (n : ℤ)*k
def binIndex (t : ℝ) (n p : ℕ) (x : ℝ) := groupBin n p (logBin t x)
def binValue (t : ℝ) (n p : ℕ) (k : ℤ) := (binStart n p k : ℝ)*t

variable {n p : ℕ} {a b : ℤ} {t x y : ℝ}

theorem groupBin_bounds (hn : 0 < n) (p : ℕ) (a : ℤ) :
    binStart n p (groupBin n p a) ≤ a ∧ a < binStart n p (groupBin n p a) + n := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have hl := Int.emod_nonneg (a-(p:ℤ)) hp.ne'
  have hr := Int.emod_lt_of_pos (a-(p:ℤ)) hp
  have he := Int.emod_add_mul_ediv (a-(p:ℤ)) (n:ℤ)
  unfold binStart groupBin
  omega

theorem binValue_error (hn : 0 < n) (ht : 0 < t) (p : ℕ) (x : ℝ) :
    |x - binValue t n p (binIndex t n p x)| ≤ n*t := by
  obtain ⟨hl,hr⟩ := groupBin_bounds hn p (logBin t x)
  have h₁ : (binStart n p (binIndex t n p x) : ℝ) ≤ logBin t x := by exact_mod_cast hl
  have h₂ : (logBin t x : ℝ) + 1 ≤ (binStart n p (binIndex t n p x) : ℝ) + n := by
    exact_mod_cast (Int.add_one_le_of_lt hr)
  have h := remainderBin_mem ht x
  unfold remainderBin at h
  unfold binValue
  rw [abs_of_nonneg (by linarith only [h.1,mul_le_mul_of_nonneg_right h₁ ht.le])]
  linarith only [h.2,mul_le_mul_of_nonneg_right h₂ ht.le]

theorem binStart_residue (hp : p < n) (k : ℤ) : (binStart n p k % (n:ℤ)).toNat = p := by
  rw [binStart,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem groupBin_split (hp : p < n) (hab : |a-b| ≤ 1)
    (hg : groupBin n p a < groupBin n p b) : (max a b % (n:ℤ)).toNat = p := by
  have hn : 0 < n := by omega
  have hs : binStart n p (groupBin n p a) + n ≤ binStart n p (groupBin n p b) := by
    unfold binStart
    have h := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hg) (Int.natCast_nonneg n)
    linarith
  have ha := groupBin_bounds hn p a
  have hb := groupBin_bounds hn p b
  rw [abs_le] at hab
  rw [show max a b = binStart n p (groupBin n p b) by omega]
  exact binStart_residue hp _

theorem binIndex_split (ht : 0 < t) (hp : p < n)
    (hg : binIndex t n p x ≠ binIndex t n p y) :
    t ≤ |x-y| ∨ (max (logBin t x) (logBin t y) % (n:ℤ)).toNat = p := by
  rcases lt_or_ge 1 |logBin t x - logBin t y| with he|he
  · exact Or.inl (gap_of_bins ht he)
  right
  rcases lt_or_gt_of_ne hg with hh|hh
  · exact groupBin_split hp he hh
  rw [max_comm]
  exact groupBin_split hp (by rwa [abs_sub_comm]) hh

end StrongAdditivity
