import StrongAdditivity.SpreadGains
import StrongAdditivity.FixedMaximum
import StrongAdditivity.CycleData

/-! # Deleting or inserting zero directions preserves the full objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A D B E : Type} [Fintype I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {K : I → Matrix B E ℂ} {L R : I → ReferenceIsometry D A}
    {m n : Matching I}
variable {u : Regulation I} {C : CMatrix I} {a : ℝ} {o : Ordering u}

theorem g_congruent {X : CMatrix D} (hx : 0 ≤ X) (V : ReferenceIsometry D A) :
    g (V.matrix * X * V.matrixᴴ) = g X := by
  let Y := CFC.sqrt X
  have hh : Y * Yᴴ = X := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hx
  have he := G_left Y _ V.isometry
  rw [Matrix.mul_assoc]
  rwa [G,G,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y,hh] at he

theorem link_congruent {X Z : CMatrix D} (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (V : ReferenceIsometry D A) :
    link (V.matrix*X*V.matrixᴴ) (V.matrix*Z*V.matrixᴴ) = link X Z := by
  have hh {H E : CMatrix D} (h : 0 ≤ H) (he : 0 ≤ E) {r : ℝ} (hr : 0 ≤ r) :
      mixGain (V.matrix*H*V.matrixᴴ) (r • (V.matrix*E*V.matrixᴴ)) = mixGain H (r • E) := by
    rw [mixGain,mixGain,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.add_mul,← Matrix.mul_add,
      g_congruent (add_nonneg h (smul_nonneg hr he)),g_congruent h,g_congruent (smul_nonneg hr he)]
  unfold link
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [gainBoth,hh hx hz hr.1.le,hh hz hx hr.1.le]

omit [Nonempty I] [Fintype I] in
theorem row_spread (L R : I → ReferenceIsometry D A) (Y : I → CMatrix D) (i) :
    rowG (spread L R Y) i = (L i).matrix * rowG Y i * (L i).matrixᴴ := by
  rw [rowG,spread,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc (R i).matrixᴴ,(R i).isometry,Matrix.one_mul]
  simp only [rowG,Matrix.mul_assoc]

omit [Nonempty I] [Fintype I] in
theorem col_spread (L R : I → ReferenceIsometry D A) (Y : I → CMatrix D) (i) :
    colG (spread L R Y) i = (R i).matrix * colG Y i * (R i).matrixᴴ := by
  have he : adjBlocks (spread L R Y) = spread R L (adjBlocks Y) := by
    funext j
    rw [adjBlocks,spread,spread,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_mul,adjBlocks,Matrix.mul_assoc]
  have hh := row_spread R L (adjBlocks Y) i
  rw [← he] at hh
  simpa only [adjBlocks,rowG,colG,conjTranspose_conjTranspose] using hh

omit [Nonempty I] in
theorem Aligned.penalty_eq (hl : Aligned u L R) (Y : I → CMatrix D) :
    penalty u (spread L R Y) (Set.Ioc 0 1) = penalty u Y (Set.Ioc 0 1) := by
  simp only [penalty_link,Matching.sumPairs,Matching.total,row_spread,col_spread,hl.1,hl.2,
    link_congruent (rowG_pos _ _) (rowG_pos _ _),link_congruent (colG_pos _ _) (colG_pos _ _)]

variable [DecidableEq I]

theorem Aligned.objective_eq (hl : Aligned u L R) (h : CycleData u K C a) (o : Ordering u)
    (Y : I → CMatrix D) : objective o K C (spread L R Y) = objective o K C Y := by
  rw [objective,objective,hl.base h.row h.col h.linked,hl.penalty_eq,hl.probes]

theorem Aligned.reduce (hl : Aligned u L R) (h : CycleData u K C a) {Y : I → CMatrix D}
    (hy : Attains o K C (spread L R Y)) : Attains o K C Y := by
  refine ⟨by rw [← mass_spread L R Y]; exact hy.unit,?_⟩
  intro X
  have hx := hy.best (spread L R X)
  rwa [hl.objective_eq h,hl.objective_eq h,mass_spread] at hx

end StrongAdditivity.IntegralProbe
