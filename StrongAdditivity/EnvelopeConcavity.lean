import StrongAdditivity.EnvelopeJet

/-! # Concavity on the full nonnegative orthant -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

open Filter Topology

theorem line_blend (D E : Data) (s : ℝ) :
    line D (E-D) s = (1-s) • D + s • E := by
  rw [line,sub_smul,one_smul,smul_sub]
  abel

theorem blend_inside {D E : Data} (hD : interiorData D) (hE : interiorData E)
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : interiorData (line D (E-D) s) := by
  rw [line_blend]
  exact ⟨fun i => add_pos (mul_pos (sub_pos.mpr hs.2) (hD.1 i)) (mul_pos hs.1 (hE.1 i)),
    fun i => add_pos (mul_pos (sub_pos.mpr hs.2) (hD.2 i)) (mul_pos hs.1 (hE.2 i))⟩

theorem blend_envelope {D E : Data} {d a b : ℝ} (hd : 0 < d)
    (hD : interiorData D) (hE : interiorData E) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    a • envelope d D + b • envelope d E ≤ envelope d (a • D + b • E) := by
  have h := (along_concave hd (blend_inside hD hE)).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb he
  simpa only [alongLine,line_blend,smul_eq_mul,mul_zero,mul_one,zero_add,
    sub_zero,one_smul,zero_smul,add_zero,sub_self,show 1-b = a by linarith] using h

def bump (d : ℝ) (D : Data) := D + d • ((fun _ => 1,fun _ => 1) : Data)

theorem inside_bump {d : ℝ} {D : Data} (hd : 0 < d) (hD : 0 ≤ D) :
    interiorData (bump d D) :=
  ⟨fun i => add_pos_of_nonneg_of_pos (hD.1 i) (mul_pos hd zero_lt_one),
    fun i => add_pos_of_nonneg_of_pos (hD.2 i) (mul_pos hd zero_lt_one)⟩

theorem bump_blend (d : ℝ) (D E : Data) {a b : ℝ} (h : a+b=1) :
    a • bump d D + b • bump d E = bump d (a • D + b • E) := by
  rw [bump,bump,bump,smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul]

theorem limit_bump (D : Data) :
    Tendsto (fun d => envelope d (bump d D)) (𝓝[>] 0) (𝓝 (envelope 0 D)) := by
  have hb : Continuous (fun d : ℝ => (d,bump d D)) := by unfold bump; fun_prop
  have h : Continuous (fun d : ℝ => envelope d (bump d D)) := by
    simpa only [Function.comp_def] using cont_envelope.comp hb
  simpa only [bump,zero_smul,add_zero] using
    (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

theorem data_convex : Convex ℝ (Ici (0 : Data)) := by
  intro x hx y hy a b ha hb _
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    fun i => add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))⟩

theorem concave_envelope : ConcaveOn ℝ (Ici (0 : Data)) (envelope 0) := by
  refine ⟨data_convex,?_⟩
  intro D hD E hE a b ha hb he
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.smul (limit_bump D)).add
    (tendsto_const_nhds.smul (limit_bump E))) (limit_bump (a • D + b • E)) ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [← bump_blend d D E he]
  exact blend_envelope hd (inside_bump hd hD) (inside_bump hd hE) ha hb he

end StrongAdditivity.Bloch
