import StrongAdditivity.CoefficientGaps

/-! # Coefficient gaps from the compact singular factors of the flagged map -/

noncomputable section
namespace StrongAdditivity.CoefficientFrame
open QIT Matrix IntegralProbe RelativeLog
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {I B E J : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {a b : ℝ} {P : Matrix B J ℂ} {F : CMatrix B}

theorem support_floor (ha : 0 < a) (hp : a • (1:CMatrix J) ≤ Pᴴ * P)
    (hf : 0 ≤ F) (h : P * decoder P * F = F) : a • activePart F ≤ P * Pᴴ := by
  let W := P * decoder P
  have hh := (nonneg_iff_posSemidef.mp hf).isHermitian
  have hz : F * (1-Wᴴ) = 0 := by
    have he : W * F = F := h
    have hi := congrArg Matrix.conjTranspose he
    rw [conjTranspose_mul,hh.eq] at hi
    rw [Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have he : activePart F * Wᴴ = activePart F := by
    have hz' : activePart F * (1-Wᴴ) = 0 := by
      rw [activePart,Matrix.sub_mul,Matrix.one_mul,(ker_fix hh).mpr hz,sub_self]
    rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm] at hz'
  have hq := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_conjTranspose,active_herm hh] at hq
  have hv := conj_mono' (active_le hh).2 W
  rw [hq,he,Matrix.mul_one] at hv
  have ht := conj_mono' (decoder_bound ha hp) P
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (P * decoder P),← conjTranspose_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at ht
  exact (smul_le_smul_of_nonneg_left (hv.trans ht) ha.le).trans_eq (smul_inv_smul₀ ha.ne' _)

omit [DecidableEq B] [DecidableEq E] in
theorem piece_gram {U : Matrix B J ℂ} {V : Matrix E J ℂ} {d : J → ℝ}
    (hv : Vᴴ * V = 1) (hd : ∀ j, b ≤ d j ^ 2) :
    b • (U * Uᴴ) ≤ (U * realDiag d * Vᴴ) * (U * realDiag d * Vᴴ)ᴴ := by
  have hm : b • (1 : CMatrix J) ≤ realDiag d * (realDiag d)ᴴ := by
    rw [realDiag_adjoint,realDiag_mul,← realDiag_one J,realDiag_smul]
    exact realDiag_mono fun j => by rw [mul_one,← sq]; exact hd j
  have hh := conj_mono' hm U
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← Matrix.mul_assoc U,
    Matrix.mul_assoc (U * realDiag d),← Matrix.conjTranspose_mul] at hh
  rw [conjTranspose_mul _ Vᴴ,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc (U * realDiag d),hv,Matrix.mul_one]
  exact hh

omit [DecidableEq E] in
theorem frame_gap {K : I → Matrix B E ℂ} (P : Matrix B (Σ i, A i) ℂ)
    (Q : Matrix E (Σ i, A i) ℂ) (d : ∀ i, A i → ℝ)
    (ha : 0 < a) (hp : a • (1:CMatrix (Σ i, A i)) ≤ Pᴴ * P)
    (hq : ∀ i, (Q * slot A i)ᴴ * (Q * slot A i) = 1)
    (hb : 0 < b) (hd : ∀ i j, b ≤ d i j ^ 2)
    (hk : ∀ i, K i = (P * slot A i) * realDiag (d i) * (Q * slot A i)ᴴ) :
    (b*a) • activePart (total K) ≤ total K := by
  have h : P * decoder P * total K = total K := by
    unfold total
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hk i]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc P (decoder P) P,decode ha hp,Matrix.mul_one]
  have he : P * Pᴴ = ∑ i, (P * slot A i) * (P * slot A i)ᴴ := by
    calc
      _ = P * (1 : CMatrix (Σ i, A i)) * Pᴴ := by rw [Matrix.mul_one]
      _ = _ := by
        rw [← sum_fill A,Matrix.mul_sum,Matrix.sum_mul]
        simp only [fill,Matrix.mul_one,conjTranspose_mul,Matrix.mul_assoc]
  rw [← smul_smul]
  apply (smul_le_smul_of_nonneg_left (support_floor ha hp (total_nonneg K) h) hb.le).trans
  rw [he,Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hk i]
  exact piece_gram (hq i) (hd i)

theorem flag_gaps {K : I → Matrix B E ℂ} (ha : 0 < a) (ha' : a ≤ 1)
    (s : ∀ i, SVDBasis (K i)) (hb : 0 < b) (hd : ∀ i j, b ≤ (s i).d j ^ 2) :
    BothGaps (flagged a K) (b*a) := by
  let L := fun i => (s i).L.matrix
  let R := fun i => (s i).R.matrix
  let A := fun i => (s i).A
  let P := frame a L
  let Q := frame a R
  have hk (i : I) : flagged a K i =
      (P * slot A i) * realDiag (s i).d * (Q * slot A i)ᴴ := by
    unfold P Q
    rw [piece L R (fun i => realDiag (s i).d),flagged]
    exact congrArg (fun U => flagProj a i ⊗ₖ U) (s i).eqn
  obtain ⟨hl,hr⟩ := both_frames s ha.le ha'
  refine ⟨frame_gap P Q (fun i => (s i).d) ha hl
      (column_iso R (fun i => (s i).R.isometry) ha.le ha') hb hd hk,
    frame_gap Q P (fun i => (s i).d) ha hr
      (column_iso L (fun i => (s i).L.isometry) ha.le ha') hb hd ?_⟩
  intro i
  rw [adjBlocks,hk,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    realDiag_adjoint]
  simp only [Matrix.mul_assoc,A]

theorem flag_floor {K : I → Matrix B E ℂ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ BothGaps (flagged a K) q := by
  classical
  let s := fun i => Classical.choice (svd_exists (K i))
  obtain ⟨b,hb,hd⟩ := uniform_weights s
  exact ⟨min (b*a) 1,lt_min (mul_pos hb ha) one_pos,min_le_right _ _,
    (flag_gaps ha ha' s hb hd).weaken (min_le_left _ _)⟩

end StrongAdditivity.CoefficientFrame
