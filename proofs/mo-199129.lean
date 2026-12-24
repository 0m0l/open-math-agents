import OMAStatements.S_mo_199129
import Mathlib

open scoped ContDiff BigOperators Manifold Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace Mo199129

open Matrix Filter Topology MeasureTheory AddCircle

/-! ### Part 1: The connected real simple Lie group `SL(2, ℝ)`, `SO(2)`, and `sl(2, ℝ)` -/

abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ

local instance instFactFinrankC : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

abbrev IwSpace := Circle × ℝ × ℝ
abbrev IwE := EuclideanSpace ℝ (Fin 1) × ℝ × ℝ
abbrev IwH := ModelProd (EuclideanSpace ℝ (Fin 1)) (ModelProd ℝ ℝ)

noncomputable abbrev iwI : ModelWithCorners ℝ IwE IwH :=
  (𝓡 1).prod ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ ℝ))

def rotMat (c s : ℝ) : M2 := !![c, -s; s, c]
def diagMat (r : ℝ) : M2 := !![r, 0; 0, r⁻¹]
def unipMat (x : ℝ) : M2 := !![1, x; 0, 1]

noncomputable def iwFwdMat (p : IwSpace) : M2 :=
  rotMat (p.1 : ℂ).re (p.1 : ℂ).im * diagMat (Real.exp p.2.1) * unipMat p.2.2

lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  linarith

lemma iwFwdMat_det (p : IwSpace) : (iwFwdMat p).det = 1 := by
  simp only [iwFwdMat, Matrix.det_mul, rotMat, diagMat, unipMat, Matrix.det_fin_two_of]
  have hz := circle_re_sq_add_im_sq p.1
  have he : Real.exp p.2.1 * (Real.exp p.2.1)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
  nlinarith

noncomputable def iwFwd (p : IwSpace) : SL2R := ⟨iwFwdMat p, iwFwdMat_det p⟩

lemma sl2_col0_pos (g : SL2R) : 0 < g.1 0 0 ^ 2 + g.1 1 0 ^ 2 := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  by_contra h
  push Not at h
  have h0 : g.1 0 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  have h1 : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 0 0), sq_nonneg (g.1 1 0)]
  rw [h0, h1] at hd; norm_num at hd

noncomputable def colNorm (g : SL2R) : ℝ := Real.sqrt (g.1 0 0 ^ 2 + g.1 1 0 ^ 2)

lemma colNorm_pos (g : SL2R) : 0 < colNorm g := Real.sqrt_pos.mpr (sl2_col0_pos g)

lemma colNorm_sq (g : SL2R) : colNorm g ^ 2 = g.1 0 0 ^ 2 + g.1 1 0 ^ 2 :=
  Real.sq_sqrt (by positivity)

noncomputable def iwInvCircleAux (A : M2) : ℂ :=
  let r := Real.sqrt (A 0 0 ^ 2 + A 1 0 ^ 2)
  ⟨A 0 0 / r, A 1 0 / r⟩

lemma iwInvCircleAux_mem (g : SL2R) : iwInvCircleAux g.1 ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← (show ‖iwInvCircleAux g.1‖ ^ 2 = 1 ↔ ‖iwInvCircleAux g.1‖ = 1 from ⟨fun h => by nlinarith [norm_nonneg (iwInvCircleAux g.1)], fun h => by rw [h, one_pow]⟩),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [iwInvCircleAux]
  have hr : 0 < g.1 0 0 ^ 2 + g.1 1 0 ^ 2 := sl2_col0_pos g
  have hsq : Real.sqrt (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) ^ 2 = g.1 0 0 ^ 2 + g.1 1 0 ^ 2 :=
    Real.sq_sqrt hr.le
  field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']
  linarith

noncomputable def iwInv (g : SL2R) : IwSpace :=
  (⟨iwInvCircleAux g.1, iwInvCircleAux_mem g⟩,
   Real.log (colNorm g),
   (g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1) / (g.1 0 0 ^ 2 + g.1 1 0 ^ 2))

lemma iw_left_inv (p : IwSpace) : iwInv (iwFwd p) = p := by
  rcases p with ⟨z, a, x⟩
  have hz := circle_re_sq_add_im_sq z
  have he := Real.exp_pos a
  have h00 : (iwFwd (z, a, x)).1 0 0 = (z : ℂ).re * Real.exp a := by
    simp [iwFwd, iwFwdMat, rotMat, diagMat, unipMat]
  have h10 : (iwFwd (z, a, x)).1 1 0 = (z : ℂ).im * Real.exp a := by
    simp [iwFwd, iwFwdMat, rotMat, diagMat, unipMat]
  have h01 : (iwFwd (z, a, x)).1 0 1 =
      (z : ℂ).re * Real.exp a * x - (z : ℂ).im * (Real.exp a)⁻¹ := by
    simp [iwFwd, iwFwdMat, rotMat, diagMat, unipMat]; ring
  have h11 : (iwFwd (z, a, x)).1 1 1 =
      (z : ℂ).im * Real.exp a * x + (z : ℂ).re * (Real.exp a)⁻¹ := by
    simp [iwFwd, iwFwdMat, rotMat, diagMat, unipMat]
  have hsq : (iwFwd (z, a, x)).1 0 0 ^ 2 + (iwFwd (z, a, x)).1 1 0 ^ 2 = Real.exp a ^ 2 := by
    rw [h00, h10]; nlinarith
  have hcn : colNorm (iwFwd (z, a, x)) = Real.exp a := by
    rw [colNorm, hsq, Real.sqrt_sq he.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Subtype.ext; apply Complex.ext
    · simp only [iwInv, iwInvCircleAux]; rw [hsq, Real.sqrt_sq he.le, h00]; field_simp [he.ne']
    · simp only [iwInv, iwInvCircleAux]; rw [hsq, Real.sqrt_sq he.le, h10]; field_simp [he.ne']
  · simp [iwInv, hcn]
  · simp only [iwInv]; rw [hsq, h00, h10, h01, h11]
    have hnum : (z : ℂ).re * Real.exp a * ((z : ℂ).re * Real.exp a * x - (z : ℂ).im * (Real.exp a)⁻¹) +
        (z : ℂ).im * Real.exp a * ((z : ℂ).im * Real.exp a * x + (z : ℂ).re * (Real.exp a)⁻¹) =
        Real.exp a ^ 2 * x := by
      have hei : Real.exp a * (Real.exp a)⁻¹ = 1 := mul_inv_cancel₀ he.ne'
      calc _ = ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * Real.exp a ^ 2 * x +
          ((z : ℂ).im * (z : ℂ).re - (z : ℂ).re * (z : ℂ).im) * (Real.exp a * (Real.exp a)⁻¹) := by ring
        _ = Real.exp a ^ 2 * x := by rw [hz]; ring
    rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero 2 he.ne')]

lemma iw_right_inv (g : SL2R) : iwFwd (iwInv g) = g := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  set r : ℝ := colNorm g
  have hr : 0 < r := colNorm_pos g
  have hrne : r ≠ 0 := hr.ne'
  have hsq : r ^ 2 = g.1 0 0 ^ 2 + g.1 1 0 ^ 2 := colNorm_sq g
  have hq : g.1 0 0 ^ 2 + g.1 1 0 ^ 2 ≠ 0 := (sl2_col0_pos g).ne'
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [iwFwd, iwFwdMat, iwInv, iwInvCircleAux, rotMat, diagMat, unipMat,
      show Real.sqrt (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) = r from rfl,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    simp only [Real.exp_log hr, show Real.sqrt (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) = r from rfl,
      show colNorm g = r from rfl, mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul]
  · field_simp [hrne]
  · field_simp [hrne, hq]; rw [hsq]; linear_combination (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) * g.1 1 0 * hd
  · field_simp [hrne]
  · field_simp [hrne, hq]; rw [hsq]; linear_combination -(g.1 0 0 ^ 2 + g.1 1 0 ^ 2) * g.1 0 0 * hd

def SmoothMat {N E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace N] [ChartedSpace H' N]
    (f : N → M2) : Prop :=
  ∀ i j : Fin 2, ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => f y i j)

lemma hasDerivAt_m2_entry {f : ℝ → M2} {f' : M2} {t : ℝ} (hf : HasDerivAt f f' t)
    (i j : Fin 2) : HasDerivAt (fun s => f s i j) (f' i j) t := by
  let π : M2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact π.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_m2_of_entry {f : ℝ → M2} {f' : M2} {t : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun s => f s i j) (f' i j) t) : HasDerivAt f f' t := by
  let mk : Fin 2 → Fin 2 → ℝ →L[ℝ] M2 := fun i j => LinearMap.toContinuousLinearMap
    { toFun := fun r => Matrix.of (fun u v => if u = i ∧ v = j then r else 0)
      map_add' := fun a b => by ext u v; simp; split_ifs <;> simp
      map_smul' := fun c a => by ext u v; simp }
  have hs : HasDerivAt (fun s => ∑ i : Fin 2, ∑ j : Fin 2, mk i j (f s i j))
      (∑ i : Fin 2, ∑ j : Fin 2, mk i j (f' i j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (mk i j).hasFDerivAt.comp_hasDerivAt t (h i j)
  refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mk, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mk, Fin.sum_univ_two]

lemma contMDiff_iwFwdMat : SmoothMat iwI iwFwdMat := by
  have hz : ContMDiff iwI (modelWithCornersSelf ℝ ℂ) ∞ (fun p : IwSpace => (p.1 : ℂ)) :=
    (contMDiff_coe_sphere.of_le le_top).comp contMDiff_fst
  have hre : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => (p.1 : ℂ).re) :=
    Complex.reCLM.contMDiff.comp hz
  have him : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => (p.1 : ℂ).im) :=
    Complex.imCLM.contMDiff.comp hz
  have ha : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => p.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hx : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hea : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => Real.exp p.2.1) :=
    Real.contDiff_exp.contMDiff.comp ha
  have hena : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun p : IwSpace => (Real.exp p.2.1)⁻¹) :=
    (Real.contDiff_exp.contMDiff.comp ha.neg).congr (fun p => (Real.exp_neg p.2.1).symm)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [iwFwdMat, rotMat, diagMat, unipMat, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, neg_zero, add_zero, zero_mul,
      zero_add, mul_one, neg_mul]
  · exact fun p => (hre p).mul (hea p)
  · exact fun p => (((hre p).mul (hea p)).mul (hx p)).add ((him p).mul (hena p)).neg
  · exact fun p => (him p).mul (hea p)
  · exact fun p => (((him p).mul (hea p)).mul (hx p)).add ((hre p).mul (hena p))

lemma contMDiff_iwInv_of_mat {N E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {f : N → SL2R} (hf : SmoothMat J (fun y => (f y).1)) :
    ContMDiff J iwI ∞ (fun y => iwInv (f y)) := by
  have entry : ∀ i j : Fin 2, ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => (f y).1 i j) :=
    fun i j => (hf i j)
  have hq : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞
      (fun y => (f y).1 0 0 ^ 2 + (f y).1 1 0 ^ 2) :=
    ((entry 0 0).pow 2).add ((entry 1 0).pow 2)
  have hq_ne : ∀ y, (f y).1 0 0 ^ 2 + (f y).1 1 0 ^ 2 ≠ 0 := fun y => (sl2_col0_pos (f y)).ne'
  have hr : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => colNorm (f y)) := fun y =>
    ((Real.contDiffAt_sqrt (hq_ne y)).contMDiffAt.comp y (hq y))
  have hr_ne : ∀ y, colNorm (f y) ≠ 0 := fun y => (colNorm_pos (f y)).ne'
  have hre : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => (f y).1 0 0 / colNorm (f y)) :=
    fun y => ((entry 0 0 y).mul ((contDiffAt_inv ℝ (hr_ne y)).contMDiffAt.comp y (hr y)))
  have him : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => (f y).1 1 0 / colNorm (f y)) :=
    fun y => ((entry 1 0 y).mul ((contDiffAt_inv ℝ (hr_ne y)).contMDiffAt.comp y (hr y)))
  have hC : ContMDiff J (modelWithCornersSelf ℝ ℂ) ∞ (fun y => iwInvCircleAux (f y).1) := by
    have h1 := Complex.ofRealCLM.contMDiff.comp hre
    have h2 := (LinearMap.toContinuousLinearMap { toFun := fun r : ℝ => (r : ℂ) * Complex.I, map_add' := fun a b => by push_cast; ring, map_smul' := fun c a => by simp; ring } : ℝ →L[ℝ] ℂ).contMDiff.comp him
    refine (h1.add h2).congr fun y => ?_
    apply Complex.ext <;> simp [iwInvCircleAux, colNorm, Function.comp]
  have hfr : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let spMap : N → Metric.sphere (0 : ℂ) 1 :=
    fun y => ⟨iwInvCircleAux (f y).1, iwInvCircleAux_mem (f y)⟩
  have h0 : ContMDiff J (𝓡 1) ∞ spMap :=
    hC.codRestrict_sphere (fun y => iwInvCircleAux_mem (f y))
  let toCirc : Metric.sphere (0 : ℂ) 1 → Circle := fun z => ⟨z.1, z.2⟩
  have htoC : ContMDiff (𝓡 1) (𝓡 1) ∞ toCirc := by
    intro z
    rw [contMDiffAt_iff]
    refine ⟨continuous_id.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓡 1) z)] with u hu
      exact (extChartAt (𝓡 1) z).right_inv hu
    · exact (extChartAt (𝓡 1) z).right_inv (mem_extChartAt_target z)
  have hcirc : ContMDiff J (𝓡 1) ∞ (toCirc ∘ spMap) := htoC.comp h0
  have hlog : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞ (fun y => Real.log (colNorm (f y))) :=
    fun y => (Real.contDiffAt_log.mpr (hr_ne y)).contMDiffAt.comp y (hr y)
  have hx : ContMDiff J (modelWithCornersSelf ℝ ℝ) ∞
      (fun y => ((f y).1 0 0 * (f y).1 0 1 + (f y).1 1 0 * (f y).1 1 1) /
        ((f y).1 0 0 ^ 2 + (f y).1 1 0 ^ 2)) := fun y =>
    ((((entry 0 0).mul (entry 0 1)).add ((entry 1 0).mul (entry 1 1))) y).mul ((contDiffAt_inv ℝ (hq_ne y)).contMDiffAt.comp y (hq y))
  exact hcirc.prodMk (hlog.prodMk hx)

noncomputable def iwHomeo : IwSpace ≃ₜ SL2R where
  toFun := iwFwd
  invFun := iwInv
  left_inv := iw_left_inv
  right_inv := iw_right_inv
  continuous_toFun := (continuous_matrix fun i j => (contMDiff_iwFwdMat i j).continuous).subtype_mk _
  continuous_invFun := by
    have hq_cont : Continuous (fun g : SL2R => g.1 0 0 ^ 2 + g.1 1 0 ^ 2) := by fun_prop
    have hr_cont : Continuous colNorm := hq_cont.sqrt
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun g : SL2R => ((g.1 0 0 / colNorm g : ℝ) : ℂ)) :=
        Continuous.comp Complex.continuous_ofReal
          ((by fun_prop : Continuous fun g : SL2R => g.1 0 0).div hr_cont
            (fun g => (colNorm_pos g).ne'))
      have h2 : Continuous (fun g : SL2R => ((g.1 1 0 / colNorm g : ℝ) : ℂ) * Complex.I) :=
        (Continuous.comp Complex.continuous_ofReal
          ((by fun_prop : Continuous fun g : SL2R => g.1 1 0).div hr_cont
            (fun g => (colNorm_pos g).ne'))).mul continuous_const
      refine (h1.add h2).congr fun g => ?_
      apply Complex.ext <;> simp [iwInvCircleAux, colNorm]
    · exact hr_cont.log (fun g => (colNorm_pos g).ne')
    · exact ((by fun_prop : Continuous fun g : SL2R =>
        g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1)).div hq_cont (fun g => (sl2_col0_pos g).ne')

local instance instSL2RCharted : ChartedSpace IwH SL2R where
  atlas := (fun e => iwHomeo.symm.toOpenPartialHomeomorph ≫ₕ e) '' atlas IwH IwSpace
  chartAt g := iwHomeo.symm.toOpenPartialHomeomorph ≫ₕ chartAt IwH (iwHomeo.symm g)
  mem_chart_source g := ⟨trivial, mem_chart_source IwH (iwHomeo.symm g)⟩
  chart_mem_atlas g := ⟨chartAt IwH (iwHomeo.symm g), chart_mem_atlas IwH _, rfl⟩

local instance instSL2RConnected : ConnectedSpace SL2R :=
  { toNonempty := ⟨1⟩
    isPreconnected_univ := by
      rw [← Set.range_eq_univ.mpr iwHomeo.surjective]
      exact isPreconnected_range iwHomeo.continuous }

lemma iwChart_eq (g : SL2R) :
    chartAt IwH g = iwHomeo.symm.toOpenPartialHomeomorph ≫ₕ chartAt IwH (iwHomeo.symm g) := rfl

local instance instSL2RManifold : IsManifold iwI ∞ SL2R where
  compatible := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have hcomp := StructureGroupoid.compatible (G := contDiffGroupoid ∞ iwI) he he'
    convert hcomp using 1
    ext x <;> simp

lemma contMDiff_iwHomeo : ContMDiff iwI iwI ∞ iwHomeo := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨iwHomeo.continuous.continuousAt, ?_⟩
  have hch : chartAt IwH (iwHomeo p) =
      iwHomeo.symm.toOpenPartialHomeomorph ≫ₕ chartAt IwH p := by
    rw [iwChart_eq, iwHomeo.symm_apply_apply]
  have hext : (extChartAt iwI (iwHomeo p) ∘ iwHomeo ∘ (extChartAt iwI p).symm) =
      (extChartAt iwI p ∘ (extChartAt iwI p).symm) := by
    funext y
    have h1 : (extChartAt iwI (iwHomeo p)) (iwHomeo ((extChartAt iwI p).symm y)) =
        iwI ((chartAt IwH (iwHomeo p)) (iwHomeo ((extChartAt iwI p).symm y))) := rfl
    have h2 : (extChartAt iwI p) ((extChartAt iwI p).symm y) =
        iwI ((chartAt IwH p) ((extChartAt iwI p).symm y)) := rfl
    simp only [Function.comp_apply, h1, h2, hch, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.symm_apply_apply]
  rw [hext]
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := iwI) p)] with y hy
    exact (extChartAt iwI p).right_inv hy
  · exact (extChartAt iwI p).right_inv (mem_extChartAt_target p)

lemma contMDiff_iwHomeo_symm : ContMDiff iwI iwI ∞ iwHomeo.symm := by
  intro g
  rw [contMDiffAt_iff]
  refine ⟨iwHomeo.symm.continuous.continuousAt, ?_⟩
  have hch := iwChart_eq g
  have hext : (extChartAt iwI (iwHomeo.symm g) ∘ iwHomeo.symm ∘ (extChartAt iwI g).symm) =
      (extChartAt iwI (iwHomeo.symm g) ∘ (extChartAt iwI (iwHomeo.symm g)).symm) := by
    funext y
    have hsym : (extChartAt iwI g).symm y = iwHomeo ((extChartAt iwI (iwHomeo.symm g)).symm y) := by
      simp only [extChartAt, hch, OpenPartialHomeomorph.extend,
        OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.coe_trans_symm,
        PartialEquiv.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]; rfl
    simp only [Function.comp_apply, hsym, Homeomorph.symm_apply_apply]
  rw [hext]
  have htgt : (extChartAt iwI (iwHomeo.symm g)).target ∈ 𝓝[Set.range iwI] (extChartAt iwI g g) := by
    have heq : extChartAt iwI g g = extChartAt iwI (iwHomeo.symm g) (iwHomeo.symm g) := by
      simp only [extChartAt, hch, OpenPartialHomeomorph.extend,
        OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_apply,
        Homeomorph.toOpenPartialHomeomorph_apply]; rfl
    rw [heq]
    exact nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := iwI) (iwHomeo.symm g))
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [htgt] with y hy
    exact (extChartAt iwI (iwHomeo.symm g)).right_inv hy
  · have heq : extChartAt iwI g g = extChartAt iwI (iwHomeo.symm g) (iwHomeo.symm g) := by
      simp only [extChartAt, hch, OpenPartialHomeomorph.extend,
        OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_apply,
        Homeomorph.toOpenPartialHomeomorph_apply]; rfl
    rw [heq]
    exact (extChartAt iwI (iwHomeo.symm g)).right_inv (mem_extChartAt_target _)

lemma contMDiff_sl2_val : SmoothMat iwI (fun g : SL2R => g.1) := fun i j =>
  ((contMDiff_iwFwdMat i j).comp contMDiff_iwHomeo_symm).congr
    (fun g => by
      exact (congrArg (fun a : SL2R => a.1 i j) (iwHomeo.apply_symm_apply g)).symm)

lemma contMDiff_to_sl2 {N E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {f : N → SL2R} (hf : SmoothMat J (fun y => (f y).1)) :
    ContMDiff J iwI ∞ f :=
  (contMDiff_iwHomeo.comp (contMDiff_iwInv_of_mat hf)).congr (fun y => (iw_right_inv (f y)).symm)

lemma sl2_inv_val (g : SL2R) : (g⁻¹).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hmul : g.1 * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  calc (g⁻¹).1 = (g⁻¹).1 * (g.1 * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0]) := by rw [hmul, mul_one]
    _ = ((g⁻¹).1 * g.1) * !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by rw [Matrix.mul_assoc]
    _ = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by rw [h1, one_mul]

local instance instSL2RLieGroup : LieGroup iwI ∞ SL2R where
  contMDiff_mul := by
    apply contMDiff_to_sl2
    have h1 : SmoothMat (iwI.prod iwI) (fun p : SL2R × SL2R => p.1.1) :=
      fun i j => (contMDiff_sl2_val i j).comp contMDiff_fst
    have h2 : SmoothMat (iwI.prod iwI) (fun p : SL2R × SL2R => p.2.1) :=
      fun i j => (contMDiff_sl2_val i j).comp contMDiff_snd
    intro i j
    have hm : ContMDiff (iwI.prod iwI) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : SL2R × SL2R => p.1.1 i 0 * p.2.1 0 j + p.1.1 i 1 * p.2.1 1 j) :=
      fun p => ((h1 i 0 p).mul (h2 0 j p)).add ((h1 i 1 p).mul (h2 1 j p))
    exact hm.congr fun p => by simp [Matrix.mul_apply, Fin.sum_univ_two]
  contMDiff_inv := by
    apply contMDiff_to_sl2
    have entry : ∀ i j : Fin 2, ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞
        (fun g : SL2R => g.1 i j) :=
      fun i j => contMDiff_sl2_val i j
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [sl2_inv_val, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact entry 1 1
    · exact (entry 0 1).neg
    · exact (entry 1 0).neg
    · exact entry 0 0

/-! #### Lie algebra `sl(2, ℝ)`, basis, Killing form, `exp`, `log`, `Ad`, and `SO(2)` -/

def bJ : sl2 := ⟨!![0, -1; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
def bH : sl2 := ⟨!![1, 0; 0, -1], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
def bS : sl2 := ⟨!![0, 1; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

lemma sl2_decomp (X : sl2) :
    X = ((X.1 1 0 - X.1 0 1) / 2) • bJ + (X.1 0 0) • bH + ((X.1 0 1 + X.1 1 0) / 2) • bS := by
  have htr : X.1 0 0 + X.1 1 1 = 0 := by have h : X.1.trace = 0 := X.2; rw [Matrix.trace_fin_two] at h; exact h
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [bJ, bH, bS] <;> linarith

noncomputable def sl2Basis : Module.Basis (Fin 3) ℝ sl2 :=
  Module.Basis.mk (v := ![bJ, bH, bS])
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h00 : (∑ i : Fin 3, c i • (![bJ, bH, bS] i)).1 0 0 = 0 := by rw [hc]; rfl
      have h01 : (∑ i : Fin 3, c i • (![bJ, bH, bS] i)).1 0 1 = 0 := by rw [hc]; rfl
      have h10 : (∑ i : Fin 3, c i • (![bJ, bH, bS] i)).1 1 0 = 0 := by rw [hc]; rfl
      simp [Fin.sum_univ_three, bJ, bH, bS] at h00 h01 h10
      intro i; fin_cases i <;> simp <;> linarith)
    (by
      rintro X -
      rw [sl2_decomp X]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

local instance instSl2Nontrivial : Nontrivial sl2 :=
  ⟨bJ, 0, fun h => by have := congrArg (fun Y : sl2 => Y.1 1 0) h; simp [bJ] at this⟩

lemma bracket_JH : ⁅bJ, bH⁆ = (2 : ℝ) • bS := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bJ, bH, bS, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma bracket_JS : ⁅bJ, bS⁆ = (-2 : ℝ) • bH := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bJ, bH, bS, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma bracket_HS : ⁅bH, bS⁆ = (-2 : ℝ) • bJ := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bJ, bH, bS, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma ad_trace_sl2 (X Y : sl2) :
    LinearMap.trace ℝ sl2 ((LieAlgebra.ad ℝ sl2 X).comp (LieAlgebra.ad ℝ sl2 Y)) =
      4 * (X.1 * Y.1).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ sl2Basis]
  have htr : X.1 0 0 + X.1 1 1 = 0 := by have h : X.1.trace = 0 := X.2; rw [Matrix.trace_fin_two] at h; exact h
  have htrY : Y.1 0 0 + Y.1 1 1 = 0 := by have h : Y.1.trace = 0 := Y.2; rw [Matrix.trace_fin_two] at h; exact h
  have hcomp : ∀ i : Fin 3,
      sl2Basis.repr (((LieAlgebra.ad ℝ sl2 X).comp (LieAlgebra.ad ℝ sl2 Y)) (sl2Basis i)) i =
        (LinearMap.toMatrix sl2Basis sl2Basis
          ((LieAlgebra.ad ℝ sl2 X).comp (LieAlgebra.ad ℝ sl2 Y))) i i := fun i => by simp [LinearMap.toMatrix_apply]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, ← hcomp]
  have repr_eq : ∀ Z : sl2,
      sl2Basis.repr Z 0 = (Z.1 1 0 - Z.1 0 1) / 2 ∧
      sl2Basis.repr Z 1 = Z.1 0 0 ∧
      sl2Basis.repr Z 2 = (Z.1 0 1 + Z.1 1 0) / 2 := by
    intro Z
    have hZ : Z = ((Z.1 1 0 - Z.1 0 1) / 2) • sl2Basis 0 +
        (Z.1 0 0) • sl2Basis 1 + ((Z.1 0 1 + Z.1 1 0) / 2) • sl2Basis 2 := by
      simpa [sl2Basis] using sl2_decomp Z
    refine ⟨?_, ?_, ?_⟩ <;> (conv_lhs => rw [hZ]) <;> simp [map_add, map_smul]
  rw [(repr_eq _).1, (repr_eq _).2.1, (repr_eq _).2.2]
  have hX11 : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right htr
  have hY11 : Y.1 1 1 = -Y.1 0 0 := eq_neg_of_add_eq_zero_right htrY
  have hbr : ∀ A B : sl2, (⁅A, B⁆ : sl2).1 = A.1 * B.1 - B.1 * A.1 := fun _ _ => rfl
  simp only [sl2Basis, Module.Basis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons, LinearMap.comp_apply,
    LieAlgebra.ad_apply, hbr, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace_fin_two, bJ, bH, bS, Matrix.of_apply, Fin.isValue, hX11, hY11]
  ring

local instance instSl2Killing : LieAlgebra.IsKilling ℝ sl2 where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro X hX
    have hkill : ∀ Y : sl2, 4 * (X.1 * Y.1).trace = 0 := by
      intro Y
      rw [Matrix.trace_mul_comm, ← ad_trace_sl2]
      exact (LieIdeal.mem_killingCompl (R := ℝ) (L := sl2) (I := ⊤)).mp hX Y trivial
    have hJ := hkill bJ
    have hH := hkill bH
    have hS := hkill bS
    have htr : X.1 0 0 + X.1 1 1 = 0 := by have h : X.1.trace = 0 := X.2; rw [Matrix.trace_fin_two] at h; exact h
    simp [bJ, bH, bS, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hJ hH hS
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

noncomputable def sl2ToIwE : sl2 ≃ₗ[ℝ] IwE where
  toFun X := (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (X.1 1 0 - X.1 0 1) / 2),
              (X.1 0 0, (X.1 0 1 + X.1 1 0) / 2))
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp; ring
    · simp
    · simp; ring
  map_smul' r X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp; ring
    · simp
    · simp; ring
  invFun p := (p.1 0) • bJ + p.2.1 • bH + p.2.2 • bS
  left_inv X := (sl2_decomp X).symm
  right_inv p := by
    rcases p with ⟨u, a, b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i; simp [bJ, bH, bS]
    · simp [bJ, bH, bS]
    · simp [bJ, bH, bS]; ring

lemma exp_sl2_det (X : sl2) : (NormedSpace.exp X.1).det = 1 := by
  have htr : X.1 0 0 + X.1 1 1 = 0 := by have h : X.1.trace = 0 := X.2; rw [Matrix.trace_fin_two] at h; exact h
  let f : ℝ → ℝ := fun t => (NormedSpace.exp (t • X.1)).det
  have hdf : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    let E : ℝ → M2 := fun s => NormedSpace.exp (s • X.1)
    have hE : HasDerivAt E (E t * X.1) t := hasDerivAt_exp_smul_const X.1 t
    have eij : ∀ i j, HasDerivAt (fun s => E s i j) ((E t * X.1) i j) t :=
      fun i j => hasDerivAt_m2_entry hE i j
    have h1 := ((eij 0 0).mul (eij 1 1)).sub ((eij 0 1).mul (eij 1 0))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      Matrix.det_fin_two (E s))).congr_deriv ?_
    have hX11 : X.1 1 1 = -X.1 0 0 := by linarith
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hX11]; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hdf t).differentiableAt) (fun t => (hdf t).deriv) 1 0
  simpa [f, NormedSpace.exp_zero] using hc

noncomputable def slExp (X : sl2) : SL2R := ⟨NormedSpace.exp X.1, exp_sl2_det X⟩

lemma slExp_zero : slExp 0 = 1 := by
  apply Subtype.ext; simp [slExp, NormedSpace.exp_zero]

lemma slExp_add_smul (X : sl2) (s t : ℝ) :
    slExp ((s + t) • X) = slExp (s • X) * slExp (t • X) := by
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • X.1) =
    NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    ((Commute.refl X.1).smul_left s |>.smul_right t)

def slAd (g : SL2R) : sl2 →ₗ[ℝ] sl2 where
  toFun X := ⟨g.1 * X.1 * (g⁻¹).1, by
    change (g.1 * X.1 * (g⁻¹).1).trace = 0
    rw [Matrix.trace_mul_cycle, show (g⁻¹).1 * g.1 = 1 from congrArg Subtype.val (inv_mul_cancel g), one_mul]; exact X.2⟩
  map_add' X Y := by apply Subtype.ext; simp [mul_add, add_mul]
  map_smul' r X := by apply Subtype.ext; simp

lemma slExp_conj (g : SL2R) (X : sl2) : g * slExp X * g⁻¹ = slExp (slAd g X) := by
  apply Subtype.ext
  let u : M2ˣ := ⟨g.1, (g⁻¹).1, congrArg Subtype.val (mul_inv_cancel g),
    congrArg Subtype.val (inv_mul_cancel g)⟩
  change g.1 * NormedSpace.exp X.1 * (g⁻¹).1 = NormedSpace.exp (g.1 * X.1 * (g⁻¹).1)
  simpa [u] using (Matrix.exp_units_conj u X.1).symm

lemma slAd_deriv (X Y : sl2) :
    HasDerivAt (fun t : ℝ => sl2ToIwE (slAd (slExp (t • X)) Y)) (sl2ToIwE ⁅X, Y⁆) 0 := by
  let L : M2 →L[ℝ] IwE :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A =>
          (WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (A 1 0 - A 0 1) / 2),
           (A 0 0, (A 0 1 + A 1 0) / 2))
        map_add' := fun A B => by
          refine Prod.ext (by ext i; simp; ring) (Prod.ext (by simp) (by simp; ring))
        map_smul' := fun r A => by
          refine Prod.ext (by ext i; simp; ring) (Prod.ext (by simp) (by simp; ring)) }
  have hexp : ∀ A : M2, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := fun A => by
    have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.1) * Y.1) (X.1 * Y.1) 0 := by
    exact (hexp X.1).mul_const Y.1
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X.1))) (-X.1) 0 := hexp (-X.1)
  have hprod : HasDerivAt
      (fun t : ℝ => (NormedSpace.exp (t • X.1) * Y.1) * NormedSpace.exp (t • (-X.1)))
      (X.1 * Y.1 - Y.1 * X.1) 0 := by
    have hp := h1.mul h2
    refine hp.congr_deriv ?_; simp [NormedSpace.exp_zero, sub_eq_add_neg, Matrix.mul_assoc]
  have heq : (fun t : ℝ => sl2ToIwE (slAd (slExp (t • X)) Y)) =
      fun t : ℝ => L ((NormedSpace.exp (t • X.1) * Y.1) * NormedSpace.exp (t • (-X.1))) := by
    funext t
    have hinv : (slExp (t • X))⁻¹ = slExp ((-t) • X) := by
      rw [inv_eq_iff_mul_eq_one, ← slExp_add_smul, add_neg_cancel, zero_smul, slExp_zero]
    have hsm : (-t) • X.1 = t • (-X.1) := by rw [neg_smul, smul_neg]
    have hc : (( (-t) • X : sl2) : M2) = t • (-X.1) := by change (-t) • X.1 = t • (-X.1); rw [neg_smul, smul_neg]
    change L (NormedSpace.exp (t • X.1) * Y.1 * (slExp (t • X))⁻¹.1) = _
    rw [hinv]; change L (NormedSpace.exp (t • X.1) * Y.1 * NormedSpace.exp (((-t) • X : sl2) : M2)) = _
    rw [hc]
  rw [heq]
  exact L.hasFDerivAt.comp_hasDerivAt 0 hprod

def projSl2 : M2 →ₗ[ℝ] sl2 where
  toFun A := ⟨A - (A.trace / 2) • (1 : M2), by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
  map_add' A B := by apply Subtype.ext; simp [Matrix.trace_add, add_div, add_smul]; abel
  map_smul' r A := by apply Subtype.ext; simp [Matrix.trace_smul, mul_div_assoc, mul_smul, smul_sub]

lemma projSl2_coe (X : sl2) : projSl2 X.1 = X := by
  apply Subtype.ext; change X.1 - (X.1.trace / 2) • (1 : M2) = X.1
  have h : X.1.trace = 0 := X.2; rw [h]; simp

lemma contDiff_exp_m2 : ContDiff ℝ ∞ (NormedSpace.exp : M2 → M2) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos (NormedSpace.expSeries_radius_pos ℝ M2)).analyticAt_of_mem
      (by rw [NormedSpace.expSeries_radius_eq_top]; simp)).contDiffAt

lemma slExp_local_diffeo :
    ∃ U : Set IwE, IsOpen U ∧ (0 : IwE) ∈ U ∧
      ∃ W : Set SL2R, IsOpen W ∧ (1 : SL2R) ∈ W ∧
        ∃ log : SL2R → sl2,
          (∀ x ∈ U, slExp (sl2ToIwE.symm x) ∈ W ∧ log (slExp (sl2ToIwE.symm x)) = sl2ToIwE.symm x) ∧
          (∀ a ∈ W, sl2ToIwE (log a) ∈ U ∧ slExp (log a) = a) ∧
          ContMDiffOn iwI (modelWithCornersSelf ℝ IwE) ∞ (sl2ToIwE ∘ log) W := by
  let embCLM : IwE →L[ℝ] M2 :=
    LinearMap.toContinuousLinearMap (sl2.subtype.comp sl2ToIwE.symm.toLinearMap)
  let prjCLM : M2 →L[ℝ] IwE :=
    LinearMap.toContinuousLinearMap (sl2ToIwE.toLinearMap.comp projSl2)
  let F : IwE → IwE := fun x => prjCLM (NormedSpace.exp (embCLM x))
  have hF_smooth : ContDiff ℝ ∞ F :=
    prjCLM.contDiff.comp ((contDiff_exp_m2).comp embCLM.contDiff)
  have hF_zero : F 0 = 0 := by
    change sl2ToIwE (projSl2 (NormedSpace.exp (embCLM 0))) = 0; rw [map_zero, NormedSpace.exp_zero]; convert map_zero sl2ToIwE; apply Subtype.ext; simp [projSl2, Matrix.trace_fin_two]
  have hF_deriv : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ IwE : IwE →L[ℝ] IwE) 0 := by
    have h1 := prjCLM.hasStrictFDerivAt.comp (0 : IwE)
      ((show HasStrictFDerivAt (NormedSpace.exp : M2 → M2) (1 : M2 →L[ℝ] M2) (embCLM 0) by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp 0 embCLM.hasStrictFDerivAt)
    have hid : prjCLM.comp (((1 : M2 →L[ℝ] M2)).comp embCLM) =
        (ContinuousLinearEquiv.refl ℝ IwE : IwE →L[ℝ] IwE) := by
      ext x <;> simp [prjCLM, embCLM, projSl2_coe]
    change HasStrictFDerivAt F (prjCLM.comp (((1 : M2 →L[ℝ] M2)).comp embCLM)) 0 at h1
    rwa [hid] at h1
  let φ : OpenPartialHomeomorph IwE IwE :=
    hF_deriv.toOpenPartialHomeomorph F
  have h0_src : (0 : IwE) ∈ φ.source := hF_deriv.mem_toOpenPartialHomeomorph_source
  have htr_cont : Continuous (fun x : IwE => (NormedSpace.exp (embCLM x)).trace) :=
    (by simp only [Matrix.trace_fin_two]; fun_prop : Continuous fun A : M2 => A.trace).comp (contDiff_exp_m2.continuous.comp embCLM.continuous)
  have hfd_cont : Continuous (fun x : IwE => fderiv ℝ F x) :=
    hF_smooth.continuous_fderiv (by simp)
  let U : Set IwE := φ.source ∩
    {x : IwE | 0 < (NormedSpace.exp (embCLM x)).trace} ∩
    {x : IwE | ‖ContinuousLinearMap.id ℝ IwE - fderiv ℝ F x‖ < 1}
  have hU_open : IsOpen U :=
    (φ.open_source.inter (isOpen_lt continuous_const htr_cont)).inter
      (isOpen_lt (continuous_norm.comp (continuous_const.sub hfd_cont)) continuous_const)
  have h0_U : (0 : IwE) ∈ U := by
    refine ⟨⟨h0_src, ?_⟩, ?_⟩
    · simp [embCLM, NormedSpace.exp_zero, Matrix.trace_fin_two]
    · change ‖ContinuousLinearMap.id ℝ IwE - fderiv ℝ F 0‖ < 1; rw [hF_deriv.hasFDerivAt.fderiv]; simp
  let Vimg : Set IwE := φ '' U
  have hV_open : IsOpen Vimg :=
    φ.isOpen_image_of_subset_source hU_open (Set.inter_subset_left.trans Set.inter_subset_left)
  let W : Set SL2R := {g : SL2R | prjCLM g.1 ∈ Vimg ∧ 0 < g.1.trace}
  have hW_open : IsOpen W :=
    (hV_open.preimage (prjCLM.continuous.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((by simp only [Matrix.trace_fin_two]; fun_prop : Continuous fun A : M2 => A.trace).comp continuous_subtype_val))
  have h1_W : (1 : SL2R) ∈ W := by
    refine ⟨⟨0, h0_U, ?_⟩, by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
    change F 0 = prjCLM 1
    rw [hF_zero]; symm; change sl2ToIwE (projSl2 1) = 0; convert map_zero sl2ToIwE; apply Subtype.ext; simp [projSl2, Matrix.trace_fin_two]
  let log : SL2R → sl2 := fun g => sl2ToIwE.symm (φ.symm (prjCLM g.1))
  refine ⟨U, hU_open, h0_U, W, hW_open, h1_W, log, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨⟨x, hx, rfl⟩, hx.1.2⟩, ?_⟩
    simp only [log]
    exact congrArg sl2ToIwE.symm (φ.left_inv hx.1.1)
  · intro g ⟨⟨x, hx, hgx⟩, hgtr⟩
    have hsymm : φ.symm (prjCLM g.1) = x := by rw [← hgx]; exact φ.left_inv hx.1.1
    have hlog : sl2ToIwE (log g) = x := by simp [log, hsymm]
    refine ⟨hlog ▸ hx, ?_⟩
    have hexp_eq : log g = sl2ToIwE.symm x := by simp [log, hsymm]
    rw [hexp_eq]
    apply Subtype.ext
    set A : M2 := NormedSpace.exp (embCLM x)
    have hprj : projSl2 A = projSl2 g.1 := sl2ToIwE.injective hgx
    have hdet_eq : ∀ B : M2, B.det = 1 → (B.trace / 2) ^ 2 = 1 - (projSl2 B).1.det := by
      intro B hB
      have : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hB
      simp [projSl2, Matrix.det_fin_two, Matrix.trace_fin_two]
      linarith
    have hsq : (A.trace / 2) ^ 2 = (g.1.trace / 2) ^ 2 := by
      rw [hdet_eq A (exp_sl2_det (sl2ToIwE.symm x)), hdet_eq g.1 g.2, hprj]
    have htr_eq : A.trace = g.1.trace := by
      have hApos : 0 < A.trace := hx.1.2
      nlinarith [sq_nonneg (A.trace - g.1.trace)]
    have hsub : (projSl2 A).1 = (projSl2 g.1).1 := congrArg Subtype.val hprj
    simp only [projSl2, LinearMap.coe_mk, AddHom.coe_mk, htr_eq] at hsub
    exact sub_left_inj.mp hsub
  · intro g hg
    rcases hg.1 with ⟨x, hx, hgx⟩
    have hy : prjCLM g.1 ∈ φ.target := by rw [← hgx]; exact φ.map_source hx.1.1
    have hsymm : φ.symm (prjCLM g.1) = x := by rw [← hgx]; exact φ.left_inv hx.1.1
    let u : (IwE →L[ℝ] IwE)ˣ := Units.oneSub (ContinuousLinearMap.id ℝ IwE - fderiv ℝ F x) hx.2
    have hu_val : (u : IwE →L[ℝ] IwE) = fderiv ℝ F x := by
      change (1 : IwE →L[ℝ] IwE) - (ContinuousLinearMap.id ℝ IwE - fderiv ℝ F x) = fderiv ℝ F x
      exact sub_sub_cancel _ _
    let e' : IwE ≃L[ℝ] IwE := ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ F x) (↑u⁻¹ : IwE →L[ℝ] IwE)
      (fun v => by
        have := congrArg (fun T : IwE →L[ℝ] IwE => T v) u.inv_val
        simpa [hu_val] using this)
      (fun v => by
        have := congrArg (fun T : IwE →L[ℝ] IwE => T v) u.val_inv
        simpa [hu_val] using this)
    have hfe' : HasFDerivAt φ (e' : IwE →L[ℝ] IwE) (φ.symm (prjCLM g.1)) := by
      rw [hsymm]
      exact (hF_smooth.differentiable (by simp) x).hasFDerivAt
    have hcsymm : ContDiffAt ℝ ∞ φ.symm (prjCLM g.1) :=
      φ.contDiffAt_symm hy hfe' (by rw [hsymm]; exact hF_smooth.contDiffAt)
    have hcomp : ContMDiffAt iwI (modelWithCornersSelf ℝ IwE) ∞
        (fun a : SL2R => φ.symm (prjCLM a.1)) g :=
      hcsymm.contMDiffAt.comp g (by
        have h00 := contMDiff_sl2_val 0 0; have h01 := contMDiff_sl2_val 0 1
        have h10 := contMDiff_sl2_val 1 0; have h11 := contMDiff_sl2_val 1 1
        let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.toContinuousLinearMap
          { toFun := fun r => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r)
            map_add' := fun _ _ => by ext i; simp
            map_smul' := fun _ _ => by ext i; simp }
        have hc : ContMDiff iwI (modelWithCornersSelf ℝ ℝ) ∞ (fun _ : SL2R => (1 / 2 : ℝ)) :=
          contMDiff_const
        have hsm : ContMDiff iwI (modelWithCornersSelf ℝ IwE) ∞ (fun a : SL2R =>
            (e1 ((a.1 1 0 - a.1 0 1) * (1 / 2 : ℝ)),
             ((a.1 0 0 - a.1 1 1) * (1 / 2 : ℝ), (a.1 0 1 + a.1 1 0) * (1 / 2 : ℝ)))) :=
          (e1.contMDiff.comp (fun a => ((h10 a).sub (h01 a)).mul (hc a))).prodMk_space
            (ContMDiff.prodMk_space (fun a => ((h00 a).sub (h11 a)).mul (hc a))
              (fun a => ((h01 a).add (h10 a)).mul (hc a)))
        refine (hsm.congr fun a => ?_) g
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i; fin_cases i; simp [e1, prjCLM, sl2ToIwE, projSl2]; ring
        · simp [prjCLM, sl2ToIwE, projSl2, Matrix.trace_fin_two]; ring
        · simp [prjCLM, sl2ToIwE, projSl2]; ring)
    exact (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem Filter.univ_mem
      (fun a _ => by simp [log]))).contMDiffWithinAt

/-! #### Maximal compact subgroup `SO(2)` and its Lie subalgebra `so(2)` -/

def SO2 : Subgroup SL2R where
  carrier := {g : SL2R | g.1.transpose * g.1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1).transpose * (a.1 * b.1) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.1.transpose, ha, one_mul, hb]
  inv_mem' {a} ha := by
    have h1 : a.1 * a.1.transpose = 1 := mul_eq_one_comm.mpr ha
    have hinv : (a⁻¹).1 = a.1.transpose := by
      calc (a⁻¹).1 = (a⁻¹).1 * (a.1 * a.1.transpose) := by rw [h1, mul_one]
        _ = ((a⁻¹).1 * a.1) * a.1.transpose := by rw [Matrix.mul_assoc]
        _ = a.1.transpose := by
          rw [show (a⁻¹).1 * a.1 = 1 from congrArg Subtype.val (inv_mul_cancel a), one_mul]
    change (a⁻¹).1.transpose * (a⁻¹).1 = 1
    rw [hinv, Matrix.transpose_transpose, h1]

lemma mem_SO2_iff (g : SL2R) :
    g ∈ SO2 ↔ ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ g.1 = rotMat c s := by
  constructor
  · intro hg
    have h00 : g.1 0 0 ^ 2 + g.1 1 0 ^ 2 = 1 := by
      have := congrArg (fun M : M2 => M 0 0) hg
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have h01 : g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1 = 0 := by
      have := congrArg (fun M : M2 => M 0 1) hg
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    have hg01 : g.1 0 1 = -g.1 1 0 := by linear_combination g.1 0 0 * h01 - g.1 1 0 * hd - g.1 0 1 * h00
    have hg11 : g.1 1 1 = g.1 0 0 := by linear_combination g.1 1 0 * h01 + g.1 0 0 * hd - g.1 1 1 * h00
    refine ⟨g.1 0 0, g.1 1 0, h00, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, hg01, hg11]
  · rintro ⟨c, s, hcs, hg⟩
    change g.1.transpose * g.1 = 1
    rw [hg]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

noncomputable def rotSL (θ : ℝ) : SL2R :=
  ⟨rotMat (Real.cos θ) (Real.sin θ), by
    simp [rotMat, Matrix.det_fin_two_of]; linarith [Real.cos_sq_add_sin_sq θ]⟩

lemma rotSL_mem_SO2 (θ : ℝ) : rotSL θ ∈ SO2 :=
  (mem_SO2_iff _).mpr ⟨Real.cos θ, Real.sin θ,
    by linarith [Real.cos_sq_add_sin_sq θ], rfl⟩

lemma rotSL_add (α β : ℝ) : rotSL (α + β) = rotSL α * rotSL β := by
  apply Subtype.ext
  change rotMat (Real.cos (α + β)) (Real.sin (α + β)) = rotMat (Real.cos α) (Real.sin α) * rotMat (Real.cos β) (Real.sin β)
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma isCompact_SO2 : IsCompact (SO2 : Set SL2R) := by
  have heq : (SO2 : Set SL2R) = Set.range rotSL := by
    ext g; constructor
    · intro hg
      rcases (mem_SO2_iff g).mp hg with ⟨c, s, hcs, hg'⟩
      let z : ℂ := ⟨c, s⟩
      have hz : ‖z‖ = 1 := by
        rw [← (show ‖z‖ ^ 2 = 1 ↔ ‖z‖ = 1 from ⟨fun h => by nlinarith [norm_nonneg z], fun h => by rw [h, one_pow]⟩), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linarith
      refine ⟨z.arg, Subtype.ext ?_⟩
      rw [hg', rotSL]
      have hc : Real.cos z.arg = c := by
        have := Complex.cos_arg (x := z) (by intro h; simp [h] at hz)
        simpa [hz, z] using this
      have hs : Real.sin z.arg = s := by
        have := Complex.sin_arg z
        simpa [hz, z] using this
      simp [hc, hs]
    · rintro ⟨θ, rfl⟩; exact rotSL_mem_SO2 θ
  have himg : Set.range rotSL = rotSL '' Set.Icc 0 (2 * Real.pi) := by
    ext g; constructor
    · rintro ⟨θ, rfl⟩
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      have hpos : 0 < 2 * Real.pi := by positivity
      refine ⟨θ - k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
      · have := Int.floor_le (θ / (2 * Real.pi))
        rw [le_div_iff₀ hpos] at this; linarith
      · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [div_lt_iff₀ hpos] at this; linarith
      · apply Subtype.ext
        have hc : Real.cos (θ - k * (2 * Real.pi)) = Real.cos θ := by
          simpa [sub_eq_add_neg, neg_mul] using Real.cos_add_int_mul_two_pi θ (-k)
        have hs : Real.sin (θ - k * (2 * Real.pi)) = Real.sin θ := by
          simpa [sub_eq_add_neg, neg_mul] using Real.sin_add_int_mul_two_pi θ (-k)
        simp [rotSL, hc, hs]
    · rintro ⟨θ, _, rfl⟩; exact ⟨θ, rfl⟩
  have hcont : Continuous rotSL := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop
  rw [heq, himg]
  exact isCompact_Icc.image hcont

lemma diagMat_det {r : ℝ} (hr : r ≠ 0) : (diagMat r).det = 1 := by
  change (!![r, (0 : ℝ); 0, r⁻¹] : M2).det = 1
  rw [Matrix.det_fin_two_of, mul_inv_cancel₀ hr, mul_zero, sub_zero]

lemma svd_sl2 (g : SL2R) : ∃ k₁ k₂ : SL2R, k₁ ∈ SO2 ∧ k₂ ∈ SO2 ∧
    ∃ (r : ℝ) (hr : 1 ≤ r), g = k₁ * ⟨diagMat r, diagMat_det (by linarith)⟩ * k₂ := by
  let S : M2 := g.1.transpose * g.1
  let a : ℝ := S 0 0
  let b : ℝ := S 0 1
  let d : ℝ := S 1 1
  have hsym : S 1 0 = b := by simp [S, b, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hdetS : a * d - b ^ 2 = 1 := by
    have : S.det = 1 := by simp [S, g.2]
    rw [Matrix.det_fin_two, hsym] at this; linarith
  have hapos : 0 < a := by simp [a, S, Matrix.mul_apply, Fin.sum_univ_two]; simpa [sq] using sl2_col0_pos g
  let θ : ℝ := if a - d = 0 then Real.pi / 4 else Real.arctan (2 * b / (a - d)) / 2
  have h2θ : (a - d) * Real.sin (2 * θ) = 2 * b * Real.cos (2 * θ) := by
    by_cases had : a - d = 0
    · have h2 : 2 * θ = Real.pi / 2 := by simp [θ, had]; ring
      rw [had, zero_mul, h2, Real.cos_pi_div_two, mul_zero]
    · have hθ : 2 * θ = Real.arctan (2 * b / (a - d)) := by simp [θ, had]; ring
      have ht : Real.tan (2 * θ) = 2 * b / (a - d) := by rw [hθ, Real.tan_arctan]
      have hc : Real.cos (2 * θ) ≠ 0 := by
        rw [hθ]
        exact (Real.cos_arctan_pos _).ne'
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc had] at ht
      linarith
  let R : SL2R := rotSL θ
  let D : M2 := R.1.transpose * S * R.1
  have hD01 : D 0 1 = 0 := by
    have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq θ]
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hexp : D 0 1 = b * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        (a - d) * (Real.sin θ * Real.cos θ) := by
      change ((rotMat (Real.cos θ) (Real.sin θ)).transpose * S *
        rotMat (Real.cos θ) (Real.sin θ)) 0 1 = _
      simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]
      change _ = b * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - (a - d) * (Real.sin θ * Real.cos θ)
      dsimp only [a, b, d]; rw [hsym]; ring
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    rw [hs2, hc2] at h2θ; linarith
  have hD10 : D 1 0 = 0 := by
    have : D.transpose = D := by
      simp [D, S, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← this]; exact hD01
  have hDdet : D 0 0 * D 1 1 = 1 := by
    have : D.det = 1 := by
      have hRt : R.1.transpose.det = 1 := by rw [Matrix.det_transpose]; exact R.2
      simp [D, S, hRt, R.2, g.2]
    rw [Matrix.det_fin_two, hD01, hD10] at this; linarith
  have hD00 : 0 < D 0 0 := by
    have hgr : (g * R).1.transpose * (g * R).1 = D := by
      simp [D, S, Matrix.transpose_mul, Matrix.mul_assoc]
    have : D 0 0 = (g * R).1 0 0 ^ 2 + (g * R).1 1 0 ^ 2 := by
      rw [← hgr]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [this]; exact sl2_col0_pos (g * R)
  let s0 : ℝ := Real.sqrt (D 0 0)
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr hD00
  have hD11 : D 1 1 = (D 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDdet
  have hDmat : D = !![s0 ^ 2, 0; 0, (s0⁻¹) ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [s0, Real.sq_sqrt hD00.le, hD01, hD10, hD11, inv_pow]
  let Δ0 : SL2R := ⟨diagMat s0, by simp [diagMat, mul_inv_cancel₀ hs0.ne']⟩
  let K0 : SL2R := g * R * Δ0⁻¹
  have hK0 : K0 ∈ SO2 := by
    change K0.1.transpose * K0.1 = 1
    have hinvΔ : (Δ0⁻¹).1 = diagMat (s0⁻¹) := by
      rw [sl2_inv_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [Δ0, diagMat]
    have hcalc : K0.1.transpose * K0.1 = (Δ0⁻¹).1.transpose * D * (Δ0⁻¹).1 := by
      simp [K0, D, S, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hcalc, hinvΔ, hDmat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, hs0.ne'] <;> field_simp [hs0.ne']
  have hg0 : g = K0 * Δ0 * R⁻¹ := by simp [K0, mul_assoc]
  by_cases hge : 1 ≤ s0
  · exact ⟨K0, R⁻¹, hK0, SO2.inv_mem (rotSL_mem_SO2 θ), s0, hge, hg0⟩
  · push Not at hge
    have hr : 1 ≤ s0⁻¹ := one_le_inv₀ hs0 |>.mpr hge.le
    let J0 : SL2R := rotSL (Real.pi / 2)
    have hJ0 : J0 ∈ SO2 := rotSL_mem_SO2 _
    have hconj : Δ0 = J0 * ⟨diagMat (s0⁻¹), by simp [diagMat, inv_mul_cancel₀ hs0.ne']⟩ * J0⁻¹ := by
      apply Subtype.ext
      have hJinv : (J0⁻¹).1 = !![0, 1; -1, 0] := by rw [sl2_inv_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [J0, rotSL, rotMat]
      change diagMat s0 = (rotSL (Real.pi / 2)).1 * diagMat (s0⁻¹) * (J0⁻¹).1
      rw [hJinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat, diagMat, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨K0 * J0, J0⁻¹ * R⁻¹, SO2.mul_mem hK0 hJ0,
      SO2.mul_mem (SO2.inv_mem hJ0) (SO2.inv_mem (rotSL_mem_SO2 θ)), s0⁻¹, hr, ?_⟩
    let Δ1 : SL2R := ⟨diagMat (s0⁻¹), diagMat_det (inv_ne_zero hs0.ne')⟩
    change Δ0 = J0 * Δ1 * J0⁻¹ at hconj
    change g = K0 * J0 * Δ1 * (J0⁻¹ * R⁻¹)
    rw [hg0, hconj]; group

lemma SO2_maximal_compact (L : Subgroup SL2R) (hL : IsCompact (L : Set SL2R)) (hle : SO2 ≤ L) :
    L = SO2 := by
  refine le_antisymm ?_ hle
  intro g hg
  rcases svd_sl2 g with ⟨k₁, k₂, hk₁, hk₂, r, hr, rfl⟩
  let δ : SL2R := ⟨diagMat r, diagMat_det (by linarith)⟩
  have hδ : δ ∈ L := by
    have : k₁⁻¹ * (k₁ * δ * k₂) * k₂⁻¹ ∈ L :=
      L.mul_mem (L.mul_mem (L.inv_mem (hle hk₁)) hg) (L.inv_mem (hle hk₂))
    simpa [mul_assoc] using this
  have hpow : ∀ n : ℕ, (δ ^ n).1 0 0 = r ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; change ((δ ^ n).1 * δ.1) 0 0 = r ^ n * r; rw [Matrix.mul_apply, Fin.sum_univ_two, ih]; simp [δ, diagMat]
  have hbdd : IsCompact ((fun a : SL2R => a.1 0 0) '' (L : Set SL2R)) :=
    hL.image (by fun_prop)
  rcases hbdd.bddAbove with ⟨M, hM⟩
  have hr1 : r = 1 := by
    by_contra hne
    have hgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hne)
    rcases exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : (0 : ℝ) < max M 1)) (inv_lt_one_of_one_lt₀ hgt) with ⟨n, hn⟩
    have hn' : max M 1 < r ^ n := by rw [inv_pow] at hn; exact (inv_lt_inv₀ (pow_pos (by linarith) n) (by positivity)).mp hn
    have hleM : r ^ n ≤ M := by
      rw [← hpow n]
      exact hM ⟨δ ^ n, L.pow_mem hδ n, rfl⟩
    linarith [le_max_left M 1]
  have hδ1 : δ = 1 := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [δ, diagMat, hr1]
  change k₁ * δ * k₂ ∈ SO2; rw [hδ1, mul_one]; exact SO2.mul_mem hk₁ hk₂

def so2 : LieSubalgebra ℝ sl2 where
  carrier := {X : sl2 | X.1.transpose + X.1 = 0}
  add_mem' {X Y} hX hY := by
    change (X.1 + Y.1).transpose + (X.1 + Y.1) = 0
    rw [Matrix.transpose_add]; calc X.1.transpose + Y.1.transpose + (X.1 + Y.1)
      _ = (X.1.transpose + X.1) + (Y.1.transpose + Y.1) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  zero_mem' := by change (0 : M2).transpose + 0 = 0; simp
  smul_mem' r {X} hX := by
    change (r • X.1).transpose + r • X.1 = 0
    rw [Matrix.transpose_smul, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    have hXt : X.1.transpose = -X.1 := eq_neg_of_add_eq_zero_left hX
    have hYt : Y.1.transpose = -Y.1 := eq_neg_of_add_eq_zero_left hY
    change (X.1 * Y.1 - Y.1 * X.1).transpose + (X.1 * Y.1 - Y.1 * X.1) = 0
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hXt, hYt]

lemma mem_so2_iff_bJ (X : sl2) : X ∈ so2 ↔ ∃ r : ℝ, X = r • bJ := by
  constructor
  · intro hX
    have h00 : X.1 0 0 = 0 := by
      have := congrArg (fun M : M2 => M 0 0) hX; simp at this; linarith
    have h11 : X.1 1 1 = 0 := by
      have := congrArg (fun M : M2 => M 1 1) hX; simp at this; linarith
    have h01 : X.1 1 0 + X.1 0 1 = 0 := by
      have := congrArg (fun M : M2 => M 0 1) hX; simp at this; linarith
    refine ⟨X.1 1 0, ?_⟩
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [bJ, h00, h11] <;> linarith
  · rintro ⟨r, rfl⟩
    change (r • bJ.1).transpose + r • bJ.1 = 0
    ext i j; fin_cases i <;> fin_cases j <;> (simp [bJ])

lemma slExp_smul_bJ (t : ℝ) : slExp (t • bJ) = rotSL t := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (-u • bJ.1) * (rotSL u).1) 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-bJ.1)))
        (NormedSpace.exp (s • (-bJ.1)) * (-bJ.1)) s :=
      hasDerivAt_exp_smul_const (-bJ.1) s
    have h1' : HasDerivAt (fun u : ℝ => NormedSpace.exp (-u • bJ.1))
        (NormedSpace.exp (-s • bJ.1) * (-bJ.1)) s := by
      simpa [neg_smul, smul_neg] using h1
    have h2 : HasDerivAt (fun u : ℝ => (rotSL u).1) (bJ.1 * (rotSL s).1) s := by
      apply hasDerivAt_m2_of_entry; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [rotSL, rotMat, bJ, Matrix.mul_apply, Fin.sum_univ_two]
      · exact Real.hasDerivAt_cos s
      · exact (Real.hasDerivAt_sin s).neg
      · exact Real.hasDerivAt_sin s
      · simpa using (Real.hasDerivAt_cos s).neg.neg
    have hp := h1'.mul h2
    refine hp.congr_deriv ?_
    simp [Matrix.mul_assoc]
  have hconst : NormedSpace.exp (-t • bJ.1) * (rotSL t).1 =
      NormedSpace.exp (-(0 : ℝ) • bJ.1) * (rotSL 0).1 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hconst' : NormedSpace.exp (-t • bJ.1) * (rotSL t).1 = 1 := by
    have hr0 : (rotSL 0).1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
    simpa [hr0, NormedSpace.exp_zero] using hconst
  apply Subtype.ext
  have hcoe : (slExp (t • bJ)).1 = NormedSpace.exp (t • bJ.1) := rfl
  calc (slExp (t • bJ)).1 = NormedSpace.exp (t • bJ.1) *
        (NormedSpace.exp (-t • bJ.1) * (rotSL t).1) := by rw [hcoe, hconst', mul_one]
    _ = (NormedSpace.exp (t • bJ.1) * NormedSpace.exp (-t • bJ.1)) * (rotSL t).1 := by
        rw [Matrix.mul_assoc]
    _ = (rotSL t).1 := by
        have hcm : Commute (t • bJ.1) (-t • bJ.1) := (Commute.refl bJ.1).smul_left t |>.smul_right (-t)
        have hea : NormedSpace.exp (t • bJ.1) * NormedSpace.exp (-t • bJ.1) = 1 := by
          have h0 := (NormedSpace.exp_add_of_commute hcm).symm
          rwa [show t • bJ.1 + -t • bJ.1 = 0 by rw [← add_smul, add_neg_cancel, zero_smul],
            NormedSpace.exp_zero] at h0
        rw [hea, one_mul]

lemma mem_so2_iff_exp (X : sl2) : X ∈ so2 ↔ ∀ t : ℝ, slExp (t • X) ∈ SO2 := by
  constructor
  · intro hX t
    rcases (mem_so2_iff_bJ X).mp hX with ⟨r, rfl⟩
    rw [smul_smul, slExp_smul_bJ]
    exact rotSL_mem_SO2 (t * r)
  · intro h
    have h1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X.1)).transpose) X.1.transpose 0 := by
      have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.1)) X.1 0 := by
        have hx := hasDerivAt_exp_smul_const X.1 (0 : ℝ); rwa [zero_smul, NormedSpace.exp_zero, one_mul] at hx
      let trCLM : M2 →L[ℝ] M2 := LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap
      exact trCLM.hasFDerivAt.comp_hasDerivAt 0 hexp
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.1)) X.1 0 := by
      have hx := hasDerivAt_exp_smul_const X.1 (0 : ℝ); rwa [zero_smul, NormedSpace.exp_zero, one_mul] at hx
    have hprod : HasDerivAt
        (fun t : ℝ => (NormedSpace.exp (t • X.1)).transpose * NormedSpace.exp (t • X.1))
        (X.1.transpose + X.1) 0 := by
      refine (h1.mul h2).congr_deriv ?_; simp [NormedSpace.exp_zero]
    have hconst : HasDerivAt
        (fun t : ℝ => (NormedSpace.exp (t • X.1)).transpose * NormedSpace.exp (t • X.1))
        0 0 := by
      have heq : (fun t : ℝ => (NormedSpace.exp (t • X.1)).transpose * NormedSpace.exp (t • X.1)) =
          fun _ => (1 : M2) := funext fun t => h t
      rw [heq]; exact hasDerivAt_const 0 1
    exact hprod.unique hconst

/-! ### Part 2: Spherical principal series on `L²(ℝ/πℤ)` and their `ℓ²`-direct sum -/

local instance instFactPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

abbrev P := AddCircle Real.pi
abbrev μP : Measure P := @AddCircle.haarAddCircle Real.pi instFactPiPos
abbrev H0 := Lp ℂ 2 μP

def toLpC (f : C(P, ℂ)) : H0 := ContinuousMap.toLp (E := ℂ) 2 μP ℂ f

def eB (m : ℤ) : H0 := @fourierBasis Real.pi instFactPiPos m

lemma norm_eB (m : ℤ) : ‖eB m‖ = 1 :=
  (@fourierBasis Real.pi instFactPiPos).orthonormal.1 m

lemma inner_eB (j k : ℤ) : ⟪eB j, eB k⟫_ℂ = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, norm_eB]; simp
  · rw [if_neg h]; exact (@fourierBasis Real.pi instFactPiPos).orthonormal.2 h

lemma ext_eB {x y : H0} (h : ∀ m : ℤ, ⟪eB m, x⟫_ℂ = ⟪eB m, y⟫_ℂ) : x = y :=
  (@fourierBasis Real.pi instFactPiPos).repr.injective (lp.ext (funext fun m => by rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]; exact h m))

lemma eB_eq_toLp (m : ℤ) : eB m = toLpC (@fourier Real.pi m) := by simp [eB, toLpC, coe_fourierBasis, fourierLp]

lemma fourier_pi_coe (m : ℤ) (θ : ℝ) :
    @fourier Real.pi m (θ : P) = Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

lemma toLpC_norm_sq (f : C(P, ℂ)) :
    ‖toLpC f‖ ^ 2 = (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖f (θ : P)‖ ^ 2 := by
  have h1 : ‖toLpC f‖ ^ 2 = (⟪toLpC f, toLpC f⟫_ℂ).re := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (toLpC f); simpa using this.symm
  have h2 : ⟪toLpC f, toLpC f⟫_ℂ = ∫ x : P, ⟪f x, f x⟫_ℂ ∂μP :=
    ContinuousMap.inner_toLp μP f f
  have h3 : (∫ x : P, ⟪f x, f x⟫_ℂ ∂μP).re = ∫ x : P, ‖f x‖ ^ 2 ∂μP := by
    have hint : Integrable (fun x : P => ⟪f x, f x⟫_ℂ) μP :=
      (continuous_inner.comp (f.continuous.prodMk f.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (f x)
  rw [h1, h2, h3]
  change ∫ x : P, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle = _
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage Real.pi 0 (fun x : P => ‖f x‖ ^ 2), zero_add]

lemma toLpC_norm_le_of_bound (f : C(P, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ θ : ℝ, ‖f (θ : P)‖ ≤ C) : ‖toLpC f‖ ≤ C := by
  have hsq : ‖toLpC f‖ ^ 2 ≤ C ^ 2 := by
    rw [toLpC_norm_sq]
    have hint : IntervalIntegrable (fun θ : ℝ => ‖f (θ : P)‖ ^ 2) volume 0 Real.pi :=
      ((continuous_norm.comp (f.continuous.comp continuous_quotient_mk')).pow 2).intervalIntegrable _ _
    have hle : ∫ θ in (0 : ℝ)..Real.pi, ‖f (θ : P)‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..Real.pi, C ^ 2 :=
      intervalIntegral.integral_mono_on Real.pi_pos.le hint intervalIntegrable_const
        (fun θ _ => sq_le_sq' (by linarith [norm_nonneg (f (θ : P)), hf θ]) (hf θ))
    have hc : ∫ _ in (0 : ℝ)..Real.pi, C ^ 2 = Real.pi * C ^ 2 := by simp [mul_comm]
    calc (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖f (θ : P)‖ ^ 2
      _ ≤ (Real.pi)⁻¹ * (Real.pi * C ^ 2) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hc) (inv_nonneg.mpr Real.pi_pos.le)
      _ = C ^ 2 := by field_simp [Real.pi_ne_zero]
  nlinarith [norm_nonneg (toLpC f)]

def vecC (A : M2) (θ : ℝ) : ℂ :=
  ⟨A 0 0 * Real.cos θ + A 0 1 * Real.sin θ, A 1 0 * Real.cos θ + A 1 1 * Real.sin θ⟩

lemma vecC_norm_sq (A : M2) (θ : ℝ) :
    ‖vecC A θ‖ ^ 2 =
      (A 0 0 * Real.cos θ + A 0 1 * Real.sin θ) ^ 2 +
      (A 1 0 * Real.cos θ + A 1 1 * Real.sin θ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [vecC]; ring

def matBnd (A : M2) : ℝ :=
  Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2)

lemma matBnd_inv (g : SL2R) : matBnd (g⁻¹).1 = matBnd g.1 := by
  simp only [matBnd, sl2_inv_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  congr 1; ring

lemma one_le_matBnd (g : SL2R) : 1 ≤ matBnd g.1 := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have h2 : (1 : ℝ) ≤ g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2 := by
    nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]
  exact Real.one_le_sqrt.mpr h2

lemma norm_vecC_le (A : M2) (θ : ℝ) : ‖vecC A θ‖ ≤ matBnd A := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsq : ‖vecC A θ‖ ^ 2 ≤ A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
    rw [vecC_norm_sq]
    nlinarith [sq_nonneg (A 0 0 * Real.sin θ - A 0 1 * Real.cos θ),
               sq_nonneg (A 1 0 * Real.sin θ - A 1 1 * Real.cos θ)]
  exact Real.le_sqrt_of_sq_le hsq

lemma norm_vecC_pos (g : SL2R) (θ : ℝ) : 0 < ‖vecC g.1 θ‖ := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hcs := Real.cos_sq_add_sin_sq θ
  have h1 : (1 : ℝ) ≤ matBnd g.1 ^ 2 * ‖vecC g.1 θ‖ ^ 2 := by
    have hm : matBnd g.1 ^ 2 = g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hinv : Real.cos θ = g.1 1 1 * (vecC g.1 θ).re - g.1 0 1 * (vecC g.1 θ).im ∧
        Real.sin θ = -g.1 1 0 * (vecC g.1 θ).re + g.1 0 0 * (vecC g.1 θ).im := by
      refine ⟨by simp only [vecC]; linear_combination -Real.cos θ * hd, by simp only [vecC]; linear_combination -Real.sin θ * hd⟩
    rw [hm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    set u := (vecC g.1 θ).re; set v := (vecC g.1 θ).im
    have h1' : (g.1 0 0 ^ 2 + g.1 0 1 ^ 2 + g.1 1 0 ^ 2 + g.1 1 1 ^ 2) * (u * u + v * v) =
        (g.1 1 1 * u - g.1 0 1 * v) ^ 2 + (-g.1 1 0 * u + g.1 0 0 * v) ^ 2 +
        (g.1 1 1 * v + g.1 0 1 * u) ^ 2 + (g.1 1 0 * v + g.1 0 0 * u) ^ 2 := by ring
    rw [h1', ← hinv.1, ← hinv.2]
    nlinarith [sq_nonneg (g.1 1 1 * v + g.1 0 1 * u), sq_nonneg (g.1 1 0 * v + g.1 0 0 * u)]
  by_contra h
  push Not at h
  have h0 : ‖vecC g.1 θ‖ = 0 := le_antisymm h (norm_nonneg _)
  rw [h0] at h1; norm_num at h1

lemma vecC_ne_zero (g : SL2R) (θ : ℝ) : vecC g.1 θ ≠ 0 :=
  norm_ne_zero_iff.mp (norm_vecC_pos g θ).ne'

lemma vecC_add_pi (A : M2) (θ : ℝ) : vecC A (θ + Real.pi) = -vecC A θ := by
  apply Complex.ext <;> simp [vecC, Real.cos_add_pi, Real.sin_add_pi] <;> ring

lemma vecC_one (θ : ℝ) : vecC (1 : M2) θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [vecC, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma vecC_rotSL (α θ : ℝ) : vecC (rotSL α).1 θ = Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp only [vecC, rotSL, rotMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add, Real.sin_add] <;> ring

lemma vecC_mul_of_unit (A B : M2) (θ φ : ℝ) (hB : 0 < ‖vecC B θ‖)
    (hφ : Complex.exp ((φ : ℂ) * Complex.I) = vecC B θ / (‖vecC B θ‖ : ℂ)) :
    vecC (A * B) θ = (‖vecC B θ‖ : ℂ) * vecC A φ := by
  have hc : Real.cos φ = (vecC B θ).re / ‖vecC B θ‖ := by
    have := congrArg Complex.re hφ
    rw [Complex.exp_ofReal_mul_I_re, Complex.div_ofReal_re] at this; exact this
  have hs : Real.sin φ = (vecC B θ).im / ‖vecC B θ‖ := by
    have := congrArg Complex.im hφ
    rw [Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_im] at this; exact this
  set r : ℝ := ‖vecC B θ‖
  have hne : r ≠ 0 := hB.ne'
  have hre : (vecC B θ).re = B 0 0 * Real.cos θ + B 0 1 * Real.sin θ := by
    simp [vecC, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have him : (vecC B θ).im = B 1 0 * Real.cos θ + B 1 1 * Real.sin θ := by
    simp [vecC, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hcr : r * Real.cos φ = B 0 0 * Real.cos θ + B 0 1 * Real.sin θ := by
    rw [hc, hre, mul_div_cancel₀ _ hne]
  have hsr : r * Real.sin φ = B 1 0 * Real.cos θ + B 1 1 * Real.sin θ := by
    rw [hs, him, mul_div_cancel₀ _ hne]
  apply Complex.ext
  · simp only [vecC, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
    linear_combination A 0 0 * hcr.symm + A 0 1 * hsr.symm
  · simp only [vecC, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
    linear_combination A 1 0 * hcr.symm + A 1 1 * hsr.symm

def psi (g : SL2R) (θ : ℝ) : ℝ :=
  (vecC g.1 0).arg + ∫ s in (0 : ℝ)..θ, (‖vecC g.1 s‖ ^ 2)⁻¹

lemma continuous_inv_norm_sq (g : SL2R) : Continuous (fun s : ℝ => (‖vecC g.1 s‖ ^ 2)⁻¹) := by
  have hc : Continuous (vecC g.1) := by
    have h1 : Continuous (fun s : ℝ => ((g.1 0 0 * Real.cos s + g.1 0 1 * Real.sin s : ℝ) : ℂ)) :=
      by fun_prop
    have h2 : Continuous (fun s : ℝ =>
        ((g.1 1 0 * Real.cos s + g.1 1 1 * Real.sin s : ℝ) : ℂ) * Complex.I) := by fun_prop
    refine (h1.add h2).congr fun s => ?_
    apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring
  exact ((continuous_norm.comp hc).pow 2).inv₀ (fun s => pow_ne_zero 2 (norm_vecC_pos g s).ne')

lemma hasDerivAt_psi (g : SL2R) (θ : ℝ) : HasDerivAt (psi g) (‖vecC g.1 θ‖ ^ 2)⁻¹ θ :=
  (intervalIntegral.integral_hasDerivAt_right
    ((continuous_inv_norm_sq g).intervalIntegrable (μ := volume) 0 θ)
    ((continuous_inv_norm_sq g).stronglyMeasurableAtFilter volume (𝓝 θ))
    (continuous_inv_norm_sq g).continuousAt).const_add (vecC g.1 0).arg

lemma exp_psi (g : SL2R) (θ : ℝ) :
    Complex.exp ((psi g θ : ℂ) * Complex.I) = vecC g.1 θ / (‖vecC g.1 θ‖ : ℂ) := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  let u : ℝ → ℂ := fun s =>
    Complex.exp (-((psi g s : ℂ) * Complex.I)) * (vecC g.1 s / (‖vecC g.1 s‖ : ℂ))
  have hu_deriv : ∀ s : ℝ, HasDerivAt u 0 s := by
    intro s
    let a : ℝ := (vecC g.1 s).re
    let b : ℝ := (vecC g.1 s).im
    let a' : ℝ := -g.1 0 0 * Real.sin s + g.1 0 1 * Real.cos s
    let b' : ℝ := -g.1 1 0 * Real.sin s + g.1 1 1 * Real.cos s
    have hwr : a * b' - b * a' = 1 := by
      have hcs := Real.cos_sq_add_sin_sq s
      simp only [a, b, a', b', vecC]; nlinarith
    have hrpos : 0 < ‖vecC g.1 s‖ := norm_vecC_pos g s
    have hqpos : 0 < a ^ 2 + b ^ 2 := by
      have : a ^ 2 + b ^ 2 = ‖vecC g.1 s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]; positivity
    have hda : HasDerivAt (fun t : ℝ => (vecC g.1 t).re) a' s := by
      exact (((Real.hasDerivAt_cos s).const_mul (g.1 0 0)).add ((Real.hasDerivAt_sin s).const_mul (g.1 0 1))).congr_deriv (by dsimp [a']; ring)
    have hdb : HasDerivAt (fun t : ℝ => (vecC g.1 t).im) b' s := by
      exact (((Real.hasDerivAt_cos s).const_mul (g.1 1 0)).add ((Real.hasDerivAt_sin s).const_mul (g.1 1 1))).congr_deriv (by dsimp [b']; ring)
    have hdv : HasDerivAt (vecC g.1) (⟨a', b'⟩ : ℂ) s := by
      have h := (hda.ofReal_comp).add ((hdb.ofReal_comp).mul_const Complex.I)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
      · apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    have hdq : HasDerivAt (fun t : ℝ => ‖vecC g.1 t‖ ^ 2) (2 * (a * a' + b * b')) s := by
      have h1 := (hda.pow 2).add (hdb.pow 2)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
      exact vecC_norm_sq g.1 t
    have hdr : HasDerivAt (fun t : ℝ => ‖vecC g.1 t‖) ((a * a' + b * b') / ‖vecC g.1 s‖) s := by
      have h1 := (hdq.sqrt (pow_ne_zero 2 hrpos.ne'))
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t =>
        (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
      rw [Real.sqrt_sq hrpos.le]; ring
    have hdunit : HasDerivAt (fun t : ℝ => vecC g.1 t / (‖vecC g.1 t‖ : ℂ))
        ((Complex.I * ((‖vecC g.1 s‖ ^ 2)⁻¹ : ℝ)) * (vecC g.1 s / (‖vecC g.1 s‖ : ℂ))) s := by
      have h1 := hdv.div hdr.ofReal_comp (Complex.ofReal_ne_zero.mpr hrpos.ne')
      refine h1.congr_deriv ?_
      have hrsq : ‖vecC g.1 s‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hne : (‖vecC g.1 s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      apply Complex.ext <;>
        simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul,
          ← Complex.ofReal_pow, ← Complex.ofReal_div]
      · change (a' * ‖vecC g.1 s‖ - a * ((a * a' + b * b') / ‖vecC g.1 s‖)) / ‖vecC g.1 s‖ ^ 2 =
          -((‖vecC g.1 s‖ ^ 2)⁻¹ * (b / ‖vecC g.1 s‖))
        field_simp [hrpos.ne']; rw [hrsq]; linear_combination -b * hwr
      · change (b' * ‖vecC g.1 s‖ - b * ((a * a' + b * b') / ‖vecC g.1 s‖)) / ‖vecC g.1 s‖ ^ 2 =
          (‖vecC g.1 s‖ ^ 2)⁻¹ * (a / ‖vecC g.1 s‖)
        field_simp [hrpos.ne']; rw [hrsq]; linear_combination a * hwr
    have hdexp : HasDerivAt (fun t : ℝ => Complex.exp (-((psi g t : ℂ) * Complex.I)))
        (Complex.exp (-((psi g s : ℂ) * Complex.I)) *
          (-(((‖vecC g.1 s‖ ^ 2)⁻¹ : ℝ) * Complex.I))) s :=
      (((hasDerivAt_psi g s).ofReal_comp.mul_const Complex.I).neg).cexp
    refine (hdexp.mul hdunit).congr_deriv ?_
    ring
  have hconst : u θ = u 0 :=
    is_const_of_deriv_eq_zero (fun s => (hu_deriv s).differentiableAt)
      (fun s => (hu_deriv s).deriv) θ 0
  have hu0 : u 0 = 1 := by
    have hpsi0 : psi g 0 = (vecC g.1 0).arg := by simp [psi]
    have harg := Complex.norm_mul_exp_arg_mul_I (vecC g.1 0)
    have hdiv : vecC g.1 0 / (‖vecC g.1 0‖ : ℂ) =
        Complex.exp (((vecC g.1 0).arg : ℂ) * Complex.I) := by
      rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_vecC_pos g 0).ne'), mul_comm]
      exact harg.symm
    simp only [u, hpsi0, hdiv, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hu0] at hconst
  calc Complex.exp ((psi g θ : ℂ) * Complex.I)
    _ = Complex.exp ((psi g θ : ℂ) * Complex.I) * u θ := by rw [hconst, mul_one]
    _ = (Complex.exp ((psi g θ : ℂ) * Complex.I) *
          Complex.exp (-((psi g θ : ℂ) * Complex.I))) * (vecC g.1 θ / (‖vecC g.1 θ‖ : ℂ)) := by
        simp only [u, mul_assoc]
    _ = vecC g.1 θ / (‖vecC g.1 θ‖ : ℂ) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

lemma psi_add_pi (g : SL2R) (θ : ℝ) : psi g (θ + Real.pi) = psi g θ + Real.pi := by
  let Δ : SL2R × ℝ → ℝ := fun p =>
    (∫ s in p.2..(p.2 + Real.pi), (‖vecC p.1.1 s‖ ^ 2)⁻¹) - Real.pi
  have hdiff : ∀ p : SL2R × ℝ, psi p.1 (p.2 + Real.pi) - psi p.1 p.2 - Real.pi = Δ p := by
    rintro ⟨a, t⟩
    simp only [psi, Δ]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_inv_norm_sq a).intervalIntegrable (μ := volume) 0 t)
      ((continuous_inv_norm_sq a).intervalIntegrable (μ := volume) t (t + Real.pi))
    linarith
  have hint_Z : ∀ p : SL2R × ℝ, ∃ n : ℤ, Δ p = n * (2 * Real.pi) := by
    rintro ⟨a, t⟩
    have hexp : Complex.exp (((Δ (a, t) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← hdiff (a, t)]
      push_cast
      rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, exp_psi, exp_psi,
        Complex.exp_pi_mul_I, vecC_add_pi, norm_neg]
      have hunit : vecC a.1 t / (‖vecC a.1 t‖ : ℂ) ≠ 0 :=
        div_ne_zero (norm_ne_zero_iff.mp (norm_vecC_pos a t).ne')
          (Complex.ofReal_ne_zero.mpr (norm_vecC_pos a t).ne')
      rw [neg_div, neg_div_self hunit]; norm_num
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : ((Δ (a, t) : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      rw [hn]; push_cast; ring
    exact Complex.ofReal_injective hmul
  have hΔ_cont : Continuous Δ := by
    have hf_cont : Continuous (fun q : (SL2R × ℝ) × ℝ => (‖vecC q.1.1.1 (q.1.2 + q.2)‖ ^ 2)⁻¹) := by
      have hv : Continuous (fun q : (SL2R × ℝ) × ℝ => vecC q.1.1.1 (q.1.2 + q.2)) := by
        have h1 : Continuous (fun q : (SL2R × ℝ) × ℝ =>
            ((q.1.1.1 0 0 * Real.cos (q.1.2 + q.2) +
              q.1.1.1 0 1 * Real.sin (q.1.2 + q.2) : ℝ) : ℂ)) := by fun_prop
        have h2 : Continuous (fun q : (SL2R × ℝ) × ℝ =>
            ((q.1.1.1 1 0 * Real.cos (q.1.2 + q.2) +
              q.1.1.1 1 1 * Real.sin (q.1.2 + q.2) : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact (h1.add h2).congr (fun q => by apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring)
      exact ((continuous_norm.comp hv).pow 2).inv₀
        (fun q => pow_ne_zero 2 (norm_vecC_pos q.1.1 _).ne')
    have hint_c : Continuous (fun p : SL2R × ℝ =>
        ∫ u in (0 : ℝ)..Real.pi, (‖vecC p.1.1 (p.2 + u)‖ ^ 2)⁻¹) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : SL2R × ℝ) (u : ℝ) => (‖vecC p.1.1 (p.2 + u)‖ ^ 2)⁻¹) hf_cont 0 Real.pi
    have heq : Δ = fun p : SL2R × ℝ =>
        (∫ u in (0 : ℝ)..Real.pi, (‖vecC p.1.1 (p.2 + u)‖ ^ 2)⁻¹) - Real.pi := by
      ext p; simp only [Δ, sub_left_inj]
      let fn : ℝ → ℝ := fun s => (‖vecC p.1.1 s‖ ^ 2)⁻¹
      have hc : ∫ x in (0 : ℝ)..Real.pi, fn (p.2 + x) = ∫ x in p.2 + 0..p.2 + Real.pi, fn x :=
        intervalIntegral.integral_comp_add_left fn p.2
      rw [add_zero] at hc; exact hc.symm
    rw [heq]; exact hint_c.sub continuous_const
  let kFun : SL2R × ℝ → ℤ := fun p => (hint_Z p).choose
  have hk_eq : ∀ p, (kFun p : ℝ) = Δ p / (2 * Real.pi) := fun p => by
    rw [(hint_Z p).choose_spec, mul_div_cancel_right₀ _ (by positivity)]
  have hk_cont : Continuous kFun := by
    rw [continuous_discrete_rng]
    intro n
    have hpre : kFun ⁻¹' {n} = (fun p => Δ p / (2 * Real.pi)) ⁻¹' {(n : ℝ)} := by
      ext p; simp [← hk_eq p]
    have hopen : kFun ⁻¹' {n} =
        (fun p => Δ p / (2 * Real.pi)) ⁻¹' Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo, ← hk_eq p]
      constructor
      · rintro rfl; constructor <;> linarith
      · intro ⟨h1, h2⟩
        have hlt1 : (n : ℤ) - 1 < kFun p := by exact_mod_cast (show ((n - 1 : ℤ) : ℝ) < kFun p by push_cast; linarith)
        have hlt2 : kFun p < (n : ℤ) + 1 := by exact_mod_cast (show (kFun p : ℝ) < ((n + 1 : ℤ) : ℝ) by push_cast; linarith)
        omega
    rw [hopen]
    exact isOpen_Ioo.preimage (hΔ_cont.div_const _)
  have hk_const : kFun (g, θ) = kFun (1, 0) :=
    isPreconnected_univ.constant hk_cont.continuousOn trivial trivial
  have hΔ10 : Δ (1, 0) = 0 := by
    simp [Δ, vecC_one, Complex.norm_exp_ofReal_mul_I]
  have hk10 : (kFun (1, 0) : ℝ) = 0 := by rw [hk_eq, hΔ10, zero_div]
  have hΔg : Δ (g, θ) = 0 := by
    have := (hint_Z (g, θ)).choose_spec
    change Δ (g, θ) = (kFun (g, θ) : ℝ) * (2 * Real.pi) at this
    rw [hk_const, hk10, zero_mul] at this; exact this
  linarith [hdiff (g, θ)]

def normFac (g : SL2R) : P → ℝ :=
  let fn : ℝ → ℝ := fun θ => ‖vecC g.1 θ‖
  have hper : Function.Periodic fn Real.pi := fun θ => by dsimp only [fn]; rw [vecC_add_pi, norm_neg]
  hper.lift

lemma normFac_coe (g : SL2R) (θ : ℝ) : normFac g (θ : P) = ‖vecC g.1 θ‖ := rfl

lemma continuous_normFac (g : SL2R) : Continuous (normFac g) := by
  refine continuous_coinduced_dom.mpr ?_
  have hv : Continuous (vecC g.1) := by
    have h1 : Continuous (fun s : ℝ => ((g.1 0 0 * Real.cos s + g.1 0 1 * Real.sin s : ℝ) : ℂ)) :=
      by fun_prop
    have h2 : Continuous (fun s : ℝ =>
        ((g.1 1 0 * Real.cos s + g.1 1 1 * Real.sin s : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact (h1.add h2).congr (fun s => by apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring)
  exact continuous_norm.comp hv

lemma normFac_pos (g : SL2R) (x : P) : 0 < normFac g x := by
  induction x using QuotientAddGroup.induction_on with
  | H θ => exact norm_vecC_pos g θ

def phiP (g : SL2R) : P → P :=
  Function.Periodic.lift (c := Real.pi) (f := fun θ : ℝ => (psi g θ : P)) (fun θ => by
    change ((psi g (θ + Real.pi) : ℝ) : P) = (psi g θ : P)
    rw [psi_add_pi, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero])

lemma phiP_coe (g : SL2R) (θ : ℝ) : phiP g (θ : P) = (psi g θ : P) := rfl

lemma continuous_phiP (g : SL2R) : Continuous (phiP g) :=
  continuous_coinduced_dom.mpr
    (continuous_quotient_mk'.comp (continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_psi g θ).continuousAt))

lemma mk_eq_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    (a : P) = (b : P) := by
  have h1 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast; rw [sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have hab : a - b = (2 * n : ℤ) * Real.pi := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]; push_cast; ring
  rw [QuotientAddGroup.eq]
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨-(2 * n), ?_⟩
  simp only [zsmul_eq_mul]; push_cast at hab ⊢; linarith [hab]

lemma phiP_one (x : P) : phiP 1 x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    rw [phiP_coe]
    apply mk_eq_of_exp_eq
    rw [exp_psi, show (1 : SL2R).1 = (1 : M2) from rfl, vecC_one, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]

lemma phiP_mul (g₁ g₂ : SL2R) (x : P) : phiP (g₁ * g₂) x = phiP g₁ (phiP g₂ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    simp only [phiP_coe]
    apply mk_eq_of_exp_eq
    rw [exp_psi, exp_psi]
    have hmul := vecC_mul_of_unit g₁.1 g₂.1 θ (psi g₂ θ) (norm_vecC_pos g₂ θ) (exp_psi g₂ θ)
    have hn : ‖vecC (g₁ * g₂).1 θ‖ = ‖vecC g₂.1 θ‖ * ‖vecC g₁.1 (psi g₂ θ)‖ := by
      change ‖vecC (g₁.1 * g₂.1) θ‖ = _
      rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_vecC_pos g₂ θ)]
    change vecC (g₁.1 * g₂.1) θ / (‖vecC (g₁ * g₂).1 θ‖ : ℂ) = _
    rw [hmul, hn, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (norm_vecC_pos g₂ θ).ne')]

lemma normFac_mul (g₁ g₂ : SL2R) (x : P) :
    normFac (g₁ * g₂) x = normFac g₂ x * normFac g₁ (phiP g₂ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    simp only [normFac_coe, phiP_coe]
    have hmul := vecC_mul_of_unit g₁.1 g₂.1 θ (psi g₂ θ) (norm_vecC_pos g₂ θ) (exp_psi g₂ θ)
    change ‖vecC (g₁.1 * g₂.1) θ‖ = _
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_vecC_pos g₂ θ)]

def actC (μ : ℝ) (g : SL2R) : C(P, ℂ) →ₗ[ℂ] C(P, ℂ) where
  toFun f :=
    { toFun := fun x => ((normFac g⁻¹ x ^ (-μ) : ℝ) : ℂ) * f (phiP g⁻¹ x)
      continuous_toFun := by
        have hpow : Continuous (fun x : P => normFac g⁻¹ x ^ (-μ)) :=
          Continuous.rpow_const (continuous_normFac g⁻¹) (fun x => Or.inl (normFac_pos g⁻¹ x).ne')
        exact (Complex.continuous_ofReal.comp hpow).mul (f.continuous.comp (continuous_phiP g⁻¹)) }
  map_add' f₁ f₂ := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

lemma actC_one (μ : ℝ) (f : C(P, ℂ)) : actC μ 1 f = f := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    simp [actC, phiP_one, normFac_coe, vecC_one, Complex.norm_exp_ofReal_mul_I]

lemma actC_mul (μ : ℝ) (g₁ g₂ : SL2R) (f : C(P, ℂ)) :
    actC μ (g₁ * g₂) f = actC μ g₁ (actC μ g₂ f) := by
  ext x
  have hinv : (g₁ * g₂)⁻¹ = g₂⁻¹ * g₁⁻¹ := mul_inv_rev g₁ g₂
  simp only [actC, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, hinv,
    normFac_mul, phiP_mul]
  rw [Real.mul_rpow (normFac_pos g₁⁻¹ x).le (normFac_pos g₂⁻¹ (phiP g₁⁻¹ x)).le]
  push_cast; ring

lemma actC_rotSL (μ α : ℝ) (f : C(P, ℂ)) (θ : ℝ) :
    actC μ (rotSL α) f (θ : P) = f (((θ - α : ℝ) : P)) := by
  have hinv : (rotSL α)⁻¹ = rotSL (-α) := by
    rw [inv_eq_iff_mul_eq_one, ← rotSL_add, add_neg_cancel]
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
  have hn : ‖vecC (rotSL (-α)).1 θ‖ = 1 := by
    rw [vecC_rotSL, Complex.norm_exp_ofReal_mul_I]
  have hphi : phiP (rotSL (-α)) (θ : P) = ((θ - α : ℝ) : P) := by
    rw [phiP_coe]; apply mk_eq_of_exp_eq
    rw [exp_psi, hn, Complex.ofReal_one, div_one, vecC_rotSL, sub_eq_add_neg]
  simp [actC, hinv, normFac_coe, hn, hphi]

lemma actC_fourier (μ : ℝ) (g : SL2R) (m : ℤ) (θ : ℝ) :
    actC μ g (@fourier Real.pi m) (θ : P) =
      ((‖vecC (g⁻¹).1 θ‖ ^ (-μ) : ℝ) : ℂ) *
        (vecC (g⁻¹).1 θ / (‖vecC (g⁻¹).1 θ‖ : ℂ)) ^ (2 * m) := by
  simp only [actC, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, normFac_coe,
    phiP_coe, fourier_pi_coe]
  congr 1
  rw [← exp_psi g⁻¹ θ, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma actC_l2_bound {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (g : SL2R) (f : C(P, ℂ)) :
    ‖toLpC (actC μ g f)‖ ≤ matBnd g.1 * ‖toLpC f‖ := by
  have hM : 1 ≤ matBnd g.1 := one_le_matBnd g
  have hM0 : 0 ≤ matBnd g.1 := by linarith
  have hsq : ‖toLpC (actC μ g f)‖ ^ 2 ≤ (matBnd g.1 * ‖toLpC f‖) ^ 2 := by
    rw [toLpC_norm_sq, mul_pow, toLpC_norm_sq]
    have hpt : ∀ θ : ℝ, ‖actC μ g f (θ : P)‖ ^ 2 ≤
        matBnd g.1 ^ 2 * (‖f (psi g⁻¹ θ : P)‖ ^ 2 * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹) := by
      intro θ
      have hr : 0 < ‖vecC (g⁻¹).1 θ‖ := norm_vecC_pos g⁻¹ θ
      have hpos : 0 ≤ ‖vecC (g⁻¹).1 θ‖ ^ (-μ) := Real.rpow_nonneg hr.le _
      simp only [actC, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos, normFac_coe, phiP_coe, mul_pow]
      have hrp : (‖vecC (g⁻¹).1 θ‖ ^ (-μ)) ^ 2 =
          ‖vecC (g⁻¹).1 θ‖ ^ (2 - 2 * μ) * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast (‖vecC (g⁻¹).1 θ‖ ^ (-μ)) 2, ← Real.rpow_mul hr.le,
          ← Real.rpow_natCast (‖vecC (g⁻¹).1 θ‖) 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
        congr 1; push_cast; ring
      have hrb : ‖vecC (g⁻¹).1 θ‖ ^ (2 - 2 * μ) ≤ matBnd g.1 ^ 2 := by
        have hle : ‖vecC (g⁻¹).1 θ‖ ≤ matBnd g.1 :=
          (norm_vecC_le (g⁻¹).1 θ).trans_eq (matBnd_inv g)
        calc ‖vecC (g⁻¹).1 θ‖ ^ (2 - 2 * μ)
          _ ≤ matBnd g.1 ^ (2 - 2 * μ) :=
              Real.rpow_le_rpow hr.le hle (by linarith [hμ.2])
          _ ≤ matBnd g.1 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM (by linarith [hμ.1])
          _ = matBnd g.1 ^ 2 := Real.rpow_ofNat _ 2
      rw [hrp]
      calc ‖vecC (g⁻¹).1 θ‖ ^ (2 - 2 * μ) * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹ * ‖f (psi g⁻¹ θ : P)‖ ^ 2
        _ = ‖vecC (g⁻¹).1 θ‖ ^ (2 - 2 * μ) *
              (‖f (psi g⁻¹ θ : P)‖ ^ 2 * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹) := by ring
        _ ≤ matBnd g.1 ^ 2 * (‖f (psi g⁻¹ θ : P)‖ ^ 2 * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hrb (by positivity)
    have hg_cont : Continuous (fun u : ℝ => ‖f (u : P)‖ ^ 2) :=
      (continuous_norm.comp (f.continuous.comp continuous_quotient_mk')).pow 2
    have hpsi_cont : Continuous (psi g⁻¹) :=
      continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_psi g⁻¹ θ).continuousAt
    have hint1 : IntervalIntegrable (fun θ : ℝ => ‖actC μ g f (θ : P)‖ ^ 2) volume 0 Real.pi :=
      ((continuous_norm.comp ((actC μ g f).continuous.comp continuous_quotient_mk')).pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun θ : ℝ => matBnd g.1 ^ 2 * (‖f (psi g⁻¹ θ : P)‖ ^ 2 * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹))
        volume 0 Real.pi :=
      (((hg_cont.comp hpsi_cont).mul (continuous_inv_norm_sq g⁻¹)).const_mul _).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint1 hint2 (fun θ _ => hpt θ)
    have hsub : ∫ θ in (0 : ℝ)..Real.pi, ‖f (psi g⁻¹ θ : P)‖ ^ 2 * (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹ =
        ∫ u in (0 : ℝ)..Real.pi, ‖f (u : P)‖ ^ 2 := by
      have hci := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
        (f := psi g⁻¹) (f' := fun θ => (‖vecC (g⁻¹).1 θ‖ ^ 2)⁻¹) (g := fun u => ‖f (u : P)‖ ^ 2)
        (fun θ _ => hasDerivAt_psi g⁻¹ θ) (continuous_inv_norm_sq g⁻¹).continuousOn hg_cont
      simp only [Function.comp_apply] at hci; rw [hci]
      have hper : Function.Periodic (fun u : ℝ => ‖f (u : P)‖ ^ 2) Real.pi := fun u => by
        simp [QuotientAddGroup.mk_add, AddCircle.coe_period]
      have hp : psi g⁻¹ Real.pi = psi g⁻¹ 0 + Real.pi := by simpa using psi_add_pi g⁻¹ 0
      rw [hp]
      simpa [zero_add] using hper.intervalIntegral_add_eq (psi g⁻¹ 0) 0
    rw [intervalIntegral.integral_const_mul, hsub] at hmono
    calc (Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖actC μ g f (θ : P)‖ ^ 2
      _ ≤ (Real.pi)⁻¹ * (matBnd g.1 ^ 2 * ∫ u in (0 : ℝ)..Real.pi, ‖f (u : P)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)
      _ = matBnd g.1 ^ 2 * ((Real.pi)⁻¹ * ∫ u in (0 : ℝ)..Real.pi, ‖f (u : P)‖ ^ 2) := by ring
  nlinarith [norm_nonneg (toLpC (actC μ g f)), mul_nonneg hM0 (norm_nonneg (toLpC f))]

def toLpCLM : C(P, ℂ) →L[ℂ] H0 := ContinuousMap.toLp (E := ℂ) 2 μP ℂ

lemma denseRange_toLpCLM : DenseRange toLpCLM :=
  ContinuousMap.toLp_denseRange ℂ μP ℂ (by simp)

def actL2 (μ : ℝ) (g : SL2R) : H0 →L[ℂ] H0 :=
  if hμ : μ ∈ Set.Ioo (0 : ℝ) 1 then
    (toLpCLM.toLinearMap.comp (actC μ g)).extendOfNorm toLpCLM
  else 0

lemma actL2_toLp {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (g : SL2R) (f : C(P, ℂ)) :
    actL2 μ g (toLpC f) = toLpC (actC μ g f) := by
  have hbd : ∃ C : ℝ, ∀ h : C(P, ℂ), ‖(toLpCLM.toLinearMap.comp (actC μ g)) h‖ ≤ C * ‖toLpCLM h‖ :=
    ⟨matBnd g.1, fun h => actC_l2_bound hμ g h⟩
  have heq := (toLpCLM.toLinearMap.comp (actC μ g)).extendOfNorm_eq
    denseRange_toLpCLM hbd f
  rw [actL2, dif_pos hμ]
  exact heq

lemma actL2_norm_le {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (g : SL2R) (u : H0) :
    ‖actL2 μ g u‖ ≤ matBnd g.1 * ‖u‖ := by
  have hclosed : IsClosed {v : H0 | ‖actL2 μ g v‖ ≤ matBnd g.1 * ‖v‖} :=
    isClosed_le (continuous_norm.comp (actL2 μ g).continuous)
      (continuous_const.mul continuous_norm)
  refine denseRange_toLpCLM.induction_on u hclosed fun f => ?_
  change ‖actL2 μ g (toLpC f)‖ ≤ matBnd g.1 * ‖toLpC f‖
  rw [actL2_toLp hμ]
  exact actC_l2_bound hμ g f

lemma actL2_one {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (u : H0) : actL2 μ 1 u = u := by
  refine denseRange_toLpCLM.induction_on u
    (isClosed_eq (actL2 μ 1).continuous continuous_id) fun f => ?_
  change actL2 μ 1 (toLpC f) = toLpC f
  rw [actL2_toLp hμ, actC_one]

lemma actL2_mul {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (g₁ g₂ : SL2R) (u : H0) :
    actL2 μ (g₁ * g₂) u = actL2 μ g₁ (actL2 μ g₂ u) := by
  refine denseRange_toLpCLM.induction_on u
    (isClosed_eq (actL2 μ (g₁ * g₂)).continuous
      ((actL2 μ g₁).continuous.comp (actL2 μ g₂).continuous)) fun f => ?_
  change actL2 μ (g₁ * g₂) (toLpC f) = actL2 μ g₁ (actL2 μ g₂ (toLpC f))
  rw [actL2_toLp hμ, actL2_toLp hμ, actL2_toLp hμ, actC_mul]

lemma actL2_rotSL_eB {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (α : ℝ) (m : ℤ) :
    actL2 μ (rotSL α) (eB m) =
      Complex.exp (-(2 * (m : ℂ) * (α : ℂ) * Complex.I)) • eB m := by
  rw [eB_eq_toLp, actL2_toLp hμ]
  change toLpCLM _ = _ • toLpCLM _
  rw [← map_smul]
  congr 1; ext x
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    rw [actC_rotSL, ContinuousMap.smul_apply, smul_eq_mul, fourier_pi_coe, fourier_pi_coe,
      ← Complex.exp_add]
    congr 1; push_cast; ring

lemma actL2_rotSL_norm {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (α : ℝ) (u : H0) :
    ‖actL2 μ (rotSL α) u‖ = ‖u‖ := by
  have hle : ∀ β : ℝ, ∀ v : H0, ‖actL2 μ (rotSL β) v‖ ≤ ‖v‖ := by
    intro β v
    refine denseRange_toLpCLM.induction_on v
      (isClosed_le (continuous_norm.comp (actL2 μ (rotSL β)).continuous) continuous_norm)
      fun f => ?_
    change ‖actL2 μ (rotSL β) (toLpC f)‖ ≤ ‖toLpC f‖
    rw [actL2_toLp hμ]
    have hsq : ‖toLpC (actC μ (rotSL β) f)‖ ^ 2 = ‖toLpC f‖ ^ 2 := by
      rw [toLpC_norm_sq, toLpC_norm_sq]; congr 1
      have heq : (fun θ : ℝ => ‖actC μ (rotSL β) f (θ : P)‖ ^ 2) =
          fun θ : ℝ => ‖f ((θ + (-β) : ℝ) : P)‖ ^ 2 := by
        ext θ; rw [actC_rotSL, sub_eq_add_neg]
      rw [heq, intervalIntegral.integral_comp_add_right (fun u => ‖f (u : P)‖ ^ 2) (-β)]
      have hper : Function.Periodic (fun u : ℝ => ‖f (u : P)‖ ^ 2) Real.pi := fun u => by
        simp [QuotientAddGroup.mk_add, AddCircle.coe_period]
      simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq (-β) 0
    nlinarith [norm_nonneg (toLpC (actC μ (rotSL β) f)), norm_nonneg (toLpC f)]
  refine le_antisymm (hle α u) ?_
  have hinv : actL2 μ (rotSL (-α)) (actL2 μ (rotSL α) u) = u := by
    rw [← actL2_mul hμ, ← rotSL_add, neg_add_cancel]
    have h0 : rotSL 0 = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
    rw [h0, actL2_one hμ]
  calc ‖u‖ = ‖actL2 μ (rotSL (-α)) (actL2 μ (rotSL α) u)‖ := by rw [hinv]
    _ ≤ ‖actL2 μ (rotSL α) u‖ := hle (-α) _

lemma actL2_continuous_eB {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (m : ℤ) :
    Continuous (fun g : SL2R => actL2 μ g (eB m)) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Φ : SL2R × ℝ → ℂ := fun p =>
    ((‖vecC (p.1⁻¹).1 p.2‖ ^ (-μ) : ℝ) : ℂ) *
      (vecC (p.1⁻¹).1 p.2 / (‖vecC (p.1⁻¹).1 p.2‖ : ℂ)) ^ (2 * m)
  have hΦ_cont : Continuous Φ := by
    have hv : Continuous (fun p : SL2R × ℝ => vecC (p.1⁻¹).1 p.2) := by
      have h1 : Continuous (fun p : SL2R × ℝ =>
          (((p.1⁻¹).1 0 0 * Real.cos p.2 + (p.1⁻¹).1 0 1 * Real.sin p.2 : ℝ) : ℂ)) := by fun_prop
      have h2 : Continuous (fun p : SL2R × ℝ =>
          (((p.1⁻¹).1 1 0 * Real.cos p.2 + (p.1⁻¹).1 1 1 * Real.sin p.2 : ℝ) : ℂ) * Complex.I) :=
        by fun_prop
      exact (h1.add h2).congr (fun p => by apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring)
    have hn : Continuous (fun p : SL2R × ℝ => ‖vecC (p.1⁻¹).1 p.2‖) := continuous_norm.comp hv
    have hp1 : Continuous (fun p : SL2R × ℝ => ((‖vecC (p.1⁻¹).1 p.2‖ ^ (-μ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (hn.rpow_const fun p => Or.inl (norm_vecC_pos p.1⁻¹ p.2).ne')
    have hu : Continuous (fun p : SL2R × ℝ =>
        vecC (p.1⁻¹).1 p.2 / (‖vecC (p.1⁻¹).1 p.2‖ : ℂ)) :=
      hv.div (Complex.continuous_ofReal.comp hn)
        (fun p => Complex.ofReal_ne_zero.mpr (norm_vecC_pos p.1⁻¹ p.2).ne')
    exact hp1.mul (hu.zpow₀ (2 * m) fun p => Or.inl
      (div_ne_zero (vecC_ne_zero p.1⁻¹ p.2)
        (Complex.ofReal_ne_zero.mpr (norm_vecC_pos p.1⁻¹ p.2).ne')))
  have hper : ∀ g θ, Φ (g, θ + Real.pi) = Φ (g, θ) := by
    intro g θ
    dsimp only [Φ]; rw [← actC_fourier μ g m (θ + Real.pi), ← actC_fourier μ g m θ]
    simp [QuotientAddGroup.mk_add, AddCircle.coe_period]
  have hex : ∀ θ : ℝ, ∃ U ∈ 𝓝 g₀, ∃ V ∈ 𝓝 θ,
      ∀ g ∈ U, ∀ s ∈ V, ‖Φ (g, s) - Φ (g₀, s)‖ ≤ ε / 2 := by
    intro θ
    have hc : ContinuousAt (fun p : SL2R × ℝ => Φ p - Φ (g₀, p.2)) (g₀, θ) :=
      hΦ_cont.continuousAt.sub (hΦ_cont.comp (continuous_const.prodMk continuous_snd)).continuousAt
    have hmem : {p : SL2R × ℝ | ‖Φ p - Φ (g₀, p.2)‖ < ε / 2} ∈ 𝓝 (g₀, θ) :=
      hc.preimage_mem_nhds (isOpen_lt continuous_norm continuous_const |>.mem_nhds (by simp [hε]))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨U, hU, V, hV, hsub⟩
    exact ⟨U, hU, V, hV, fun g hg s hs => (hsub ⟨hg, hs⟩).le⟩
  choose U hU V hV hUV using hex
  have hcov : Set.Icc (0 : ℝ) Real.pi ⊆ ⋃ θ : ℝ, interior (V θ) :=
    fun θ _ => Set.mem_iUnion.mpr ⟨θ, mem_interior_iff_mem_nhds.mpr (hV θ)⟩
  rcases isCompact_Icc.elim_finite_subcover (fun θ : ℝ => interior (V θ)) (fun _ => isOpen_interior) hcov with ⟨F, hF⟩
  have hUinter : (⋂ θ ∈ F, U θ) ∈ 𝓝 g₀ :=
    (Filter.biInter_finset_mem F).mpr fun θ _ => hU θ
  filter_upwards [hUinter] with g hgU
  rw [dist_eq_norm, eB_eq_toLp, actL2_toLp hμ, actL2_toLp hμ]
  change ‖toLpC (actC μ g (@fourier Real.pi m) - actC μ g₀ (@fourier Real.pi m))‖ < ε
  refine lt_of_le_of_lt (toLpC_norm_le_of_bound _ (C := ε / 2) (by linarith) fun θ => ?_) (by linarith)
  let k : ℤ := ⌊θ / Real.pi⌋
  let θ₀ : ℝ := θ - k * Real.pi
  have hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨?_, ?_⟩
    · have := Int.floor_le (θ / Real.pi); rw [le_div_iff₀ Real.pi_pos] at this; linarith
    · have := Int.lt_floor_add_one (θ / Real.pi); rw [div_lt_iff₀ Real.pi_pos] at this; linarith
  rcases Set.mem_iUnion₂.mp (hF hθ₀) with ⟨t, htF, hθV⟩
  have hmk : (θ : P) = (θ₀ : P) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k, ?_⟩; simp [θ₀, zsmul_eq_mul]; ring
  rw [hmk, ContinuousMap.sub_apply, actC_fourier, actC_fourier]
  exact hUV t g (Set.mem_iInter₂.mp hgU t htF) θ₀ (interior_subset hθV)

lemma continuous_smul_H0 {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun p : SL2R × H0 => actL2 μ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, u₀⟩
  have hM_cont : Continuous (fun g : SL2R => matBnd g.1) := by
    unfold matBnd; fun_prop
  have h1 : ∀ u : H0, ContinuousAt (fun g : SL2R => actL2 μ g u) g₀ := by
    intro u
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := matBnd g₀.1 + 1
    have hMpos : 0 < M := by linarith [one_le_matBnd g₀]
    have hspan : u ∈ (Submodule.span ℂ (Set.range eB)).topologicalClosure := by
      have : (Submodule.span ℂ (Set.range eB)).topologicalClosure = ⊤ := by
        have heq : Set.range eB = Set.range (@fourierLp Real.pi instFactPiPos 2 _) := by ext x; simp [eB, coe_fourierBasis]
        rw [heq]; exact span_fourierLp_closure_eq_top (p := 2) (by simp)
      rw [this]; trivial
    rcases Metric.mem_closure_iff.mp hspan (ε / (4 * M)) (by positivity) with ⟨w, hw, huw⟩
    rw [dist_eq_norm] at huw
    have hw_cont : Continuous (fun g : SL2R => actL2 μ g w) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨m, rfl⟩; exact actL2_continuous_eB hμ m
      · simpa using continuous_const
      · intro a b _ _ ha hb; exact (ha.add hb).congr fun g => (map_add (actL2 μ g) a b).symm
      · intro c a _ ha; exact (ha.const_smul c).congr fun g => (map_smul (actL2 μ g) c a).symm
    have hnhd1 : {g : SL2R | matBnd g.1 < M} ∈ 𝓝 g₀ :=
      hM_cont.continuousAt.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds
        (by dsimp [M]; linarith))
    have hnhd2 : {g : SL2R | ‖actL2 μ g w - actL2 μ g₀ w‖ < ε / 3} ∈ 𝓝 g₀ :=
      (hw_cont.continuousAt.sub continuousAt_const).preimage_mem_nhds
        (isOpen_lt continuous_norm continuous_const |>.mem_nhds (by simp; positivity))
    filter_upwards [Filter.inter_mem hnhd1 hnhd2] with g ⟨hgM, hgw⟩
    rw [dist_eq_norm]
    have hsplit : actL2 μ g u - actL2 μ g₀ u =
        actL2 μ g (u - w) + (actL2 μ g w - actL2 μ g₀ w) - actL2 μ g₀ (u - w) := by
      simp only [map_sub]; abel
    have hb1 : ‖actL2 μ g (u - w)‖ ≤ M * (ε / (4 * M)) :=
      (actL2_norm_le hμ g (u - w)).trans
        (mul_le_mul (le_of_lt hgM) huw.le (norm_nonneg _) hMpos.le)
    have hb2 : ‖actL2 μ g₀ (u - w)‖ ≤ M * (ε / (4 * M)) :=
      (actL2_norm_le hμ g₀ (u - w)).trans
        (mul_le_mul (by dsimp [M]; linarith) huw.le (norm_nonneg _) hMpos.le)
    have hMc : M * (ε / (4 * M)) = ε / 4 := by field_simp [hMpos.ne']
    rw [hMc] at hb1 hb2
    calc ‖actL2 μ g u - actL2 μ g₀ u‖
      _ ≤ ‖actL2 μ g (u - w) + (actL2 μ g w - actL2 μ g₀ w)‖ + ‖actL2 μ g₀ (u - w)‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ ≤ ‖actL2 μ g (u - w)‖ + ‖actL2 μ g w - actL2 μ g₀ w‖ + ‖actL2 μ g₀ (u - w)‖ := by
          linarith [norm_add_le (actL2 μ g (u - w)) (actL2 μ g w - actL2 μ g₀ w)]
      _ < ε := by
          have hw' : ‖actL2 μ g w - actL2 μ g₀ w‖ < ε / 3 := hgw
          linarith
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := matBnd g₀.1 + 1
  have hMpos : 0 < M := by linarith [one_le_matBnd g₀]
  have hn1 : {g : SL2R | matBnd g.1 < M} ∈ 𝓝 g₀ :=
    hM_cont.continuousAt.preimage_mem_nhds
      (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp [M]; linarith))
  have hn2 : {g : SL2R | dist (actL2 μ g u₀) (actL2 μ g₀ u₀) < ε / 2} ∈ 𝓝 g₀ :=
    Metric.tendsto_nhds.mp (h1 u₀) (ε / 2) (by positivity)
  filter_upwards [prod_mem_nhds (Filter.inter_mem hn1 hn2) (Metric.ball_mem_nhds u₀ (by positivity : 0 < ε / (2 * M)))] with ⟨g, u⟩ ⟨⟨hgM, hgu₀⟩, hu⟩
  change matBnd g.1 < M at hgM
  change dist (actL2 μ g u₀) (actL2 μ g₀ u₀) < ε / 2 at hgu₀
  change dist u u₀ < ε / (2 * M) at hu
  rw [dist_eq_norm] at hgu₀ hu ⊢
  have hsplit : actL2 μ g u - actL2 μ g₀ u₀ =
      actL2 μ g (u - u₀) + (actL2 μ g u₀ - actL2 μ g₀ u₀) := by simp [map_sub]
  have hb1 : ‖actL2 μ g (u - u₀)‖ ≤ ε / 2 := by
    calc ‖actL2 μ g (u - u₀)‖
      _ ≤ M * (ε / (2 * M)) := (actL2_norm_le hμ g _).trans
          (mul_le_mul hgM.le hu.le (norm_nonneg _) hMpos.le)
      _ = ε / 2 := by field_simp [hMpos.ne']
  rw [hsplit]
  linarith [norm_add_le (actL2 μ g (u - u₀)) (actL2 μ g u₀ - actL2 μ g₀ u₀)]

/-! #### Uniform infinitesimal derivative formula on basis vectors `eB m` -/

def infBasis (μ : ℝ) (X : sl2) (m : ℤ) : H0 :=
  let cJ : ℂ := ((X.1 1 0 - X.1 0 1) / 2 : ℝ)
  let cH : ℂ := (X.1 0 0 : ℝ)
  let cS : ℂ := ((X.1 0 1 + X.1 1 0) / 2 : ℝ)
  (cJ * (-2 * (m : ℂ) * Complex.I)) • eB m +
    ((cH - Complex.I * cS) * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) • eB (m + 1) +
    ((cH + Complex.I * cS) * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) • eB (m - 1)

lemma infBasis_bJ (μ : ℝ) (m : ℤ) :
    infBasis μ bJ m = (-2 * (m : ℂ) * Complex.I) • eB m := by
  simp [infBasis, bJ]

lemma infBasis_bH (μ : ℝ) (m : ℤ) :
    infBasis μ bH m =
      ((((μ : ℂ) + 2 * (m : ℂ)) / 2)) • eB (m + 1) +
      ((((μ : ℂ) - 2 * (m : ℂ)) / 2)) • eB (m - 1) := by
  simp [infBasis, bH]

lemma infBasis_bS (μ : ℝ) (m : ℤ) :
    infBasis μ bS m =
      (-Complex.I * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) • eB (m + 1) +
      (Complex.I * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) • eB (m - 1) := by
  simp [infBasis, bS]

lemma infBasis_ePlus (μ : ℝ) (m : ℤ) :
    infBasis μ bH m + Complex.I • infBasis μ bS m = ((μ : ℂ) + 2 * (m : ℂ)) • eB (m + 1) := by
  rw [infBasis_bH, infBasis_bS, smul_add, smul_smul, smul_smul]
  have h1 : (((μ : ℂ) + 2 * (m : ℂ)) / 2) +
      Complex.I * (-Complex.I * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) = (μ : ℂ) + 2 * (m : ℂ) := by
    calc _ = (1 - Complex.I ^ 2) * (((μ : ℂ) + 2 * (m : ℂ)) / 2) := by ring
      _ = (μ : ℂ) + 2 * (m : ℂ) := by rw [Complex.I_sq]; ring
  have h2 : (((μ : ℂ) - 2 * (m : ℂ)) / 2) +
      Complex.I * (Complex.I * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) = 0 := by
    calc _ = (1 + Complex.I ^ 2) * (((μ : ℂ) - 2 * (m : ℂ)) / 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have hrew : ∀ (a b c d : ℂ) (x y : H0), (a • x + b • y) + (c • x + d • y) = (a + c) • x + (b + d) • y := fun _ _ _ _ _ _ => by simp [add_smul]; abel
  rw [hrew, h1, h2, zero_smul, add_zero]

lemma infBasis_eMinus (μ : ℝ) (m : ℤ) :
    infBasis μ bH m - Complex.I • infBasis μ bS m = ((μ : ℂ) - 2 * (m : ℂ)) • eB (m - 1) := by
  rw [infBasis_bH, infBasis_bS, smul_add, smul_smul, smul_smul]
  have h1 : (((μ : ℂ) + 2 * (m : ℂ)) / 2) -
      Complex.I * (-Complex.I * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) = 0 := by
    calc _ = (1 + Complex.I ^ 2) * (((μ : ℂ) + 2 * (m : ℂ)) / 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have h2 : (((μ : ℂ) - 2 * (m : ℂ)) / 2) -
      Complex.I * (Complex.I * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) = (μ : ℂ) - 2 * (m : ℂ) := by
    calc _ = (1 - Complex.I ^ 2) * (((μ : ℂ) - 2 * (m : ℂ)) / 2) := by ring
      _ = (μ : ℂ) - 2 * (m : ℂ) := by rw [Complex.I_sq]; ring
  have hrew : ∀ (a b c d : ℂ) (x y : H0),
      (a • x + b • y) - (c • x + d • y) = (a - c) • x + (b - d) • y := fun _ _ _ _ _ _ => by
    simp [sub_smul]; abel
  rw [hrew, h1, h2, zero_smul, zero_add]

lemma rpow_bound_half_two {q β : ℝ} (hq1 : (1 / 4 : ℝ) ≤ q) (hq2 : q ≤ 4) :
    q ^ β ≤ (4 : ℝ) ^ |β| := by
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]
    exact Real.rpow_le_rpow (by linarith) hq2 hβ
  · push Not at hβ
    rw [abs_of_neg hβ]
    have h1 : q⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc q ^ β = (q⁻¹) ^ (-β) := by rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), neg_neg]
      _ ≤ (4 : ℝ) ^ (-β) := Real.rpow_le_rpow (by positivity) h1 (by linarith)

lemma uniform_deriv_eB_val (m : ℤ) (X : sl2) (μ θ : ℝ) :
    let cJ : ℂ := ((X.1 1 0 - X.1 0 1) / 2 : ℝ)
    let cH : ℂ := (X.1 0 0 : ℝ)
    let cS : ℂ := ((X.1 0 1 + X.1 1 0) / 2 : ℝ)
    let β : ℝ := -(μ / 2) - (m : ℝ)
    let z0 : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z10 : ℂ := vecC (-X.1) θ
    let q10 : ℝ := 2 * (z0.re * z10.re + z0.im * z10.im)
    (cJ * (-2 * (m : ℂ) * Complex.I)) * @fourier Real.pi m (θ : P) +
      ((cH - Complex.I * cS) * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) * @fourier Real.pi (m + 1) (θ : P) +
      ((cH + Complex.I * cS) * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) * @fourier Real.pi (m - 1) (θ : P) =
    ((β * q10 : ℝ) : ℂ) * z0 ^ (2 * m) +
      (2 * (m : ℂ)) * z0 ^ (2 * m - 1) * z10 := by
  intro cJ cH cS β z0 z10 q10
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    have h : X.1.trace = 0 := X.2; rwa [Matrix.trace_fin_two] at h
  have hX11 : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right htr
  have he : z0 ≠ 0 := Complex.exp_ne_zero _
  have hw1 : z0 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Complex.exp_ofReal_mul_I_re θ
    · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      exact Complex.exp_ofReal_mul_I_im θ
  have hw2 : z0⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have hinv : z0⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z0]; push_cast; rw [neg_mul, Complex.exp_neg]
    rw [hinv]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, sub_zero, ← Real.cos_neg θ]
      exact Complex.exp_ofReal_mul_I_re (-θ)
    · rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, ← Real.sin_neg θ]
      exact Complex.exp_ofReal_mul_I_im (-θ)
  have hcos : (Real.cos θ : ℂ) = (z0 + z0⁻¹) / 2 := by rw [hw2, hw1]; ring
  have hsin : (Real.sin θ : ℂ) = (z0 - z0⁻¹) * (-(2 : ℂ)⁻¹ * Complex.I) := by
    rw [hw2, hw1]; linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  have hq10 : (q10 : ℂ) =
      -2 * ((X.1 0 0 : ℝ) : ℂ) * ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) -
      2 * (((X.1 0 1 + X.1 1 0) : ℝ) : ℂ) * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) := by
    have hz0r : z0.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hz0i : z0.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    have hz1r : z10.re = -X.1 0 0 * Real.cos θ - X.1 0 1 * Real.sin θ := by
      simp only [z10, vecC, Matrix.neg_apply, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hz1i : z10.im = -X.1 1 0 * Real.cos θ + X.1 0 0 * Real.sin θ := by
      simp only [z10, vecC, Matrix.neg_apply, hX11, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    dsimp only [q10]; rw [hz0r, hz0i, hz1r, hz1i]; push_cast; ring
  have hz10_eq : z10 =
      -((X.1 0 0 : ℝ) : ℂ) * (Real.cos θ : ℂ) - ((X.1 0 1 : ℝ) : ℂ) * (Real.sin θ : ℂ) +
      (-((X.1 1 0 : ℝ) : ℂ) * (Real.cos θ : ℂ) + ((X.1 0 0 : ℝ) : ℂ) * (Real.sin θ : ℂ)) *
        Complex.I := by
    apply Complex.ext <;>
      simp only [z10, vecC, Matrix.neg_apply, hX11, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hfm : @fourier Real.pi m (θ : P) = z0 ^ (2 * m) := by
    rw [fourier_pi_coe]; dsimp only [z0]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hfp : @fourier Real.pi (m + 1) (θ : P) = z0 ^ (2 * m) * z0 ^ 2 := by
    rw [fourier_pi_coe]; dsimp only [z0]; rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul,
      ← Complex.exp_add]; congr 1; push_cast; ring
  have hfn : @fourier Real.pi (m - 1) (θ : P) = z0 ^ (2 * m) * (z0⁻¹) ^ 2 := by
    rw [fourier_pi_coe]; dsimp only [z0]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hzm1 : z0 ^ (2 * m - 1) = z0 ^ (2 * m) * z0⁻¹ := zpow_sub_one₀ he (2 * m)
  set u : ℂ := z0 ^ (2 * m)
  set v : ℂ := z0⁻¹
  have hvz : v * z0 = 1 := inv_mul_cancel₀ he
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcs2 : ((z0 + v) / 2) ^ 2 - ((z0 - v) * (-(2 : ℂ)⁻¹ * Complex.I)) ^ 2 =
      (z0 ^ 2 + v ^ 2) / 2 := by
    linear_combination (-(z0 - v) ^ 2 / 4) * hI2
  have hcs_p : ((z0 + v) / 2) * ((z0 - v) * (-(2 : ℂ)⁻¹ * Complex.I)) =
      -(Complex.I / 4) * (z0 ^ 2 - v ^ 2) := by ring
  rw [hfm, hfp, hfn, hzm1, Complex.ofReal_mul, hq10, hz10_eq, hcos, hsin, hcs2, hcs_p]
  dsimp only [cJ, cH, cS, β]; push_cast
  linear_combination
    (u * (m : ℂ) * (X.1 0 0 : ℂ) * v * (z0 - v)) * hI2 +
    (u * (m : ℂ) * Complex.I * ((X.1 1 0 : ℂ) - X.1 0 1)) * hvz

lemma matBnd_mul_le (P0 Q0 : M2) : matBnd (P0 * Q0) ≤ matBnd P0 * matBnd Q0 := by
  have hsq : matBnd (P0 * Q0) ^ 2 ≤ (matBnd P0 * matBnd Q0) ^ 2 := by
    rw [mul_pow, matBnd, matBnd, matBnd, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (P0 0 0 * Q0 1 0 - P0 0 1 * Q0 0 0),
               sq_nonneg (P0 0 0 * Q0 1 1 - P0 0 1 * Q0 0 1),
               sq_nonneg (P0 1 0 * Q0 1 0 - P0 1 1 * Q0 0 0),
               sq_nonneg (P0 1 0 * Q0 1 1 - P0 1 1 * Q0 0 1)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma uniform_deriv_eB (m : ℤ) (X : sl2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 → |t| ≤ δ →
      ‖((t⁻¹ : ℝ) : ℂ) • (actL2 μ (slExp (t • X)) (eB m) - eB m) - infBasis μ X m‖ ≤
        C * |t| := by
  let A : ℝ → M2 := fun t => NormedSpace.exp (t • (-X.1))
  have hA_cont : Continuous (fun t : ℝ => matBnd (A t - 1)) := by
    have : Continuous A := contDiff_exp_m2.continuous.comp (continuous_id.smul continuous_const)
    unfold matBnd; fun_prop
  have hA0 : matBnd (A 0 - 1) = 0 := by simp [A, NormedSpace.exp_zero, matBnd]
  rcases Metric.continuousAt_iff.mp hA_cont.continuousAt (1 / 2) (by norm_num) with ⟨δ₀, hδ₀, hδb⟩
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hA_near : ∀ t : ℝ, |t| ≤ δ → matBnd (A t - 1) ≤ 1 / 2 := fun t ht => by
    have hlt : dist t 0 < δ₀ := by rw [Real.dist_eq, sub_zero]; dsimp [δ] at ht; linarith
    have := hδb hlt; rw [Real.dist_eq, hA0, sub_zero] at this
    exact (le_abs_self _).trans this.le
  let M₁ : ℝ := matBnd (-X.1) + 2
  let M₂ : ℝ := matBnd ((-X.1) * (-X.1)) + 2
  have hA_bnd : ∀ t : ℝ, |t| ≤ δ → ∀ θ : ℝ,
      (1 / 2 : ℝ) ≤ ‖vecC (A t) θ‖ ∧ ‖vecC (A t) θ‖ ≤ 2 := by
    intro t ht θ
    have hsub : vecC (A t) θ - vecC 1 θ = vecC (A t - 1) θ := by
      apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring
    have hd : ‖vecC (A t) θ - vecC 1 θ‖ ≤ 1 / 2 := by
      rw [hsub]; exact (norm_vecC_le _ θ).trans (hA_near t ht)
    have h1 : ‖vecC 1 θ‖ = 1 := by rw [vecC_one, Complex.norm_exp_ofReal_mul_I]
    refine ⟨?_, ?_⟩
    · have := norm_sub_norm_le (vecC 1 θ) (vecC (A t) θ)
      rw [norm_sub_rev, h1] at this; linarith
    · have := norm_sub_norm_le (vecC (A t) θ) (vecC 1 θ)
      rw [h1] at this; linarith
  have hA_d1 : ∀ t : ℝ, HasDerivAt A (A t * (-X.1)) t :=
    fun t => hasDerivAt_exp_smul_const (-X.1) t
  have hA_d2 : ∀ t : ℝ, HasDerivAt (fun s => A s * (-X.1)) (A t * ((-X.1) * (-X.1))) t :=
    fun t => ((hA_d1 t).mul_const (-X.1)).congr_deriv (by rw [Matrix.mul_assoc])
  have hM₁_le : ∀ t : ℝ, |t| ≤ δ → ∀ θ : ℝ, ‖vecC (A t * (-X.1)) θ‖ ≤ 2 * M₁ := by
    intro t ht θ
    have hexp : A t * (-X.1) = (A t - 1) * (-X.1) + (-X.1) := by rw [sub_mul, one_mul, sub_add_cancel]
    have hadd : vecC (A t * (-X.1)) θ = vecC ((A t - 1) * (-X.1)) θ + vecC (-X.1) θ := by
      rw [hexp]; apply Complex.ext <;>
        simp only [vecC, Matrix.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add] <;> ring
    have hsubmul := matBnd_mul_le
    rw [hadd]
    have hb1 : ‖vecC ((A t - 1) * (-X.1)) θ‖ ≤ (1 / 2) * matBnd (-X.1) :=
      (norm_vecC_le _ θ).trans ((hsubmul _ _).trans
        (mul_le_mul_of_nonneg_right (hA_near t ht) (Real.sqrt_nonneg _)))
    have hb2 : ‖vecC (-X.1) θ‖ ≤ matBnd (-X.1) := norm_vecC_le _ θ
    linarith [norm_add_le (vecC ((A t - 1) * (-X.1)) θ) (vecC (-X.1) θ),
      show (0 : ℝ) ≤ matBnd (-X.1) from Real.sqrt_nonneg _]
  have hM₂_le : ∀ t : ℝ, |t| ≤ δ → ∀ θ : ℝ, ‖vecC (A t * ((-X.1) * (-X.1))) θ‖ ≤ 2 * M₂ := by
    intro t ht θ
    let Y : M2 := (-X.1) * (-X.1)
    have hexp : A t * Y = (A t - 1) * Y + Y := by rw [sub_mul, one_mul, sub_add_cancel]
    have hadd : vecC (A t * Y) θ = vecC ((A t - 1) * Y) θ + vecC Y θ := by
      rw [hexp]; apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring
    have hsubmul := matBnd_mul_le
    rw [hadd]
    have hb1 : ‖vecC ((A t - 1) * Y) θ‖ ≤ (1 / 2) * matBnd Y :=
      (norm_vecC_le _ θ).trans ((hsubmul _ _).trans
        (mul_le_mul_of_nonneg_right (hA_near t ht) (Real.sqrt_nonneg _)))
    have hb2 : ‖vecC Y θ‖ ≤ matBnd Y := norm_vecC_le _ θ
    linarith [norm_add_le (vecC ((A t - 1) * Y) θ) (vecC Y θ),
      show (0 : ℝ) ≤ matBnd Y from Real.sqrt_nonneg _]
  let B : ℝ := |(m : ℝ)| + 3
  let P4 : ℝ := (4 : ℝ) ^ B
  let Z4 : ℝ := (2 : ℝ) ^ (2 * m.natAbs + 2)
  let Q₁ : ℝ := 16 * M₁
  let Q₂ : ℝ := 8 * M₁ ^ 2 + 16 * M₂
  let C : ℝ :=
    (B * B * P4 * Q₁ ^ 2 + B * P4 * Q₂) * Z4 +
    2 * (B * P4 * Q₁) * (2 * B * Z4 * (2 * M₁)) +
    P4 * (4 * B * B * Z4 * (2 * M₁) ^ 2 + 2 * B * Z4 * (2 * M₂))
  have hM₁0 : 0 ≤ M₁ := add_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hM₂0 : 0 ≤ M₂ := add_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨δ, hδ, C, hC0, fun μ hμ t ht0 ht => ?_⟩
  let infC : C(P, ℂ) :=
    let cJ : ℂ := ((X.1 1 0 - X.1 0 1) / 2 : ℝ)
    let cH : ℂ := (X.1 0 0 : ℝ)
    let cS : ℂ := ((X.1 0 1 + X.1 1 0) / 2 : ℝ)
    (cJ * (-2 * (m : ℂ) * Complex.I)) • @fourier Real.pi m +
      ((cH - Complex.I * cS) * (((μ : ℂ) + 2 * (m : ℂ)) / 2)) • @fourier Real.pi (m + 1) +
      ((cH + Complex.I * cS) * (((μ : ℂ) - 2 * (m : ℂ)) / 2)) • @fourier Real.pi (m - 1)
  have htoLp : ((t⁻¹ : ℝ) : ℂ) • (actL2 μ (slExp (t • X)) (eB m) - eB m) - infBasis μ X m =
      toLpC (((t⁻¹ : ℝ) : ℂ) • (actC μ (slExp (t • X)) (@fourier Real.pi m) - @fourier Real.pi m) -
        infC) := by
    simp only [eB_eq_toLp, actL2_toLp hμ, infBasis, infC]
    change _ = toLpCLM _
    simp [map_sub, map_add, map_smul]; rfl
  rw [htoLp]
  refine toLpC_norm_le_of_bound _ (mul_nonneg hC0 (abs_nonneg t)) fun θ => ?_
  let β : ℝ := -(μ / 2) - (m : ℝ)
  let z : ℝ → ℂ := fun s => vecC (A s) θ
  let z1 : ℝ → ℂ := fun s => vecC (A s * (-X.1)) θ
  let z2 : ℝ → ℂ := fun s => vecC (A s * ((-X.1) * (-X.1))) θ
  let q : ℝ → ℝ := fun s => ‖z s‖ ^ 2
  let q1 : ℝ → ℝ := fun s => 2 * ((z s).re * (z1 s).re + (z s).im * (z1 s).im)
  let q2 : ℝ → ℝ := fun s =>
    2 * ((z1 s).re ^ 2 + (z s).re * (z2 s).re + (z1 s).im ^ 2 + (z s).im * (z2 s).im)
  let F : ℝ → ℂ := fun s => ((q s ^ β : ℝ) : ℂ) * (z s) ^ (2 * m)
  let F1 : ℝ → ℂ := fun s =>
    ((β * q s ^ (β - 1) * q1 s : ℝ) : ℂ) * (z s) ^ (2 * m) +
    ((q s ^ β : ℝ) : ℂ) * ((2 * (m : ℂ)) * (z s) ^ (2 * m - 1) * z1 s)
  let F2 : ℝ → ℂ := fun s =>
    (((β * (β - 1) * q s ^ (β - 2) * q1 s ^ 2 + β * q s ^ (β - 1) * q2 s) : ℝ) : ℂ) *
      (z s) ^ (2 * m) +
    2 * ((β * q s ^ (β - 1) * q1 s : ℝ) : ℂ) * ((2 * (m : ℂ)) * (z s) ^ (2 * m - 1) * z1 s) +
    ((q s ^ β : ℝ) : ℂ) *
      ((2 * (m : ℂ)) * (2 * (m : ℂ) - 1) * (z s) ^ (2 * m - 2) * (z1 s) ^ 2 +
       (2 * (m : ℂ)) * (z s) ^ (2 * m - 1) * z2 s)
  have hvec_d : ∀ (G G' : ℝ → M2) (s : ℝ), HasDerivAt G (G' s) s →
      HasDerivAt (fun u => vecC (G u) θ) (vecC (G' s) θ) s := by
    intro G G' s hG
    have eij : ∀ i j, HasDerivAt (fun u => G u i j) (G' s i j) s :=
      fun i j => hasDerivAt_m2_entry hG i j
    have hr := ((eij 0 0).mul_const (Real.cos θ)).add ((eij 0 1).mul_const (Real.sin θ))
    have hi := ((eij 1 0).mul_const (Real.cos θ)).add ((eij 1 1).mul_const (Real.sin θ))
    have hsum : HasDerivAt (fun u => ((G u 0 0 * Real.cos θ + G u 0 1 * Real.sin θ : ℝ) : ℂ) +
        ((G u 1 0 * Real.cos θ + G u 1 1 * Real.sin θ : ℝ) : ℂ) * Complex.I)
        (((G' s 0 0 * Real.cos θ + G' s 0 1 * Real.sin θ : ℝ) : ℂ) +
         ((G' s 1 0 * Real.cos θ + G' s 1 1 * Real.sin θ : ℝ) : ℂ) * Complex.I) s :=
      (hr.ofReal_comp).add ((hi.ofReal_comp).mul_const Complex.I)
    exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun u => by
      apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring)).congr_deriv (by apply Complex.ext <;> simp only [vecC, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, Matrix.add_apply, Matrix.sub_apply] <;> ring)
  have hdz : ∀ s, HasDerivAt z (z1 s) s := fun s => hvec_d A (fun u => A u * (-X.1)) s (hA_d1 s)
  have hdz1 : ∀ s, HasDerivAt z1 (z2 s) s := fun s => hvec_d (fun u => A u * (-X.1)) (fun u => A u * ((-X.1) * (-X.1))) s (hA_d2 s)
  have hdq : ∀ s, HasDerivAt q (q1 s) s := by
    intro s
    have hr : HasDerivAt (fun u => (z u).re) (z1 s).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hdz s)
    have hi : HasDerivAt (fun u => (z u).im) (z1 s).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hdz s)
    refine (((hr.pow 2).add (hi.pow 2)).congr_of_eventuallyEq (Eventually.of_forall fun u => by
      change ‖z u‖ ^ 2 = (z u).re ^ 2 + (z u).im ^ 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)).congr_deriv
      (by simp only [q1]; ring)
  have hdq1 : ∀ s, HasDerivAt q1 (q2 s) s := by
    intro s
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hdz s)
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hdz s)
    have hr1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hdz1 s)
    have hi1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hdz1 s)
    refine ((((hr.mul hr1).add (hi.mul hi1)).const_mul 2).congr_deriv ?_)
    change 2 * (((z1 s).re * (z1 s).re + (z s).re * (z2 s).re) +
      ((z1 s).im * (z1 s).im + (z s).im * (z2 s).im)) = q2 s
    simp only [q2]; ring
  have hq_pos : ∀ s, |s| ≤ δ → (1 / 4 : ℝ) ≤ q s ∧ q s ≤ 4 := fun s hs => by
    rcases hA_bnd s hs θ with ⟨h1, h2⟩
    exact ⟨by dsimp [q]; nlinarith, by dsimp [q]; nlinarith⟩
  have hz_ne : ∀ s, |s| ≤ δ → z s ≠ 0 := fun s hs =>
    norm_ne_zero_iff.mp (by linarith [(hA_bnd s hs θ).1])
  have hzpow_d : ∀ (k : ℤ) (s : ℝ), |s| ≤ δ →
      HasDerivAt (fun u => (z u) ^ k) ((k : ℂ) * (z s) ^ (k - 1) * z1 s) s := fun k s hs => by
    exact ((hasDerivAt_zpow k (z s) (Or.inl (hz_ne s hs))).comp s (hdz s)).congr_deriv (by ring)
  have hdF : ∀ s, |s| ≤ δ → HasDerivAt F (F1 s) s := by
    intro s hs
    have hqp : 0 < q s := by linarith [(hq_pos s hs).1]
    have h1 : HasDerivAt (fun u => ((q u ^ β : ℝ) : ℂ))
        ((β * q s ^ (β - 1) * q1 s : ℝ) : ℂ) s :=
      (((hdq s).rpow_const (p := β) (Or.inl hqp.ne')).ofReal_comp).congr_deriv (by push_cast; ring)
    exact (h1.mul (hzpow_d (2 * m) s hs)).congr_deriv (by simp only [F1]; push_cast; ring)
  have hdF1 : ∀ s, |s| ≤ δ → HasDerivAt F1 (F2 s) s := by
    intro s hs
    have hqp : 0 < q s := by linarith [(hq_pos s hs).1]
    have hqp1 : HasDerivAt (fun u => q u ^ (β - 1)) ((β - 1) * q s ^ (β - 2) * q1 s) s := by
      refine ((hdq s).rpow_const (p := β - 1) (Or.inl hqp.ne')).congr_deriv ?_
      rw [show β - 1 - 1 = β - 2 by ring]; ring
    have hcoeff1 : HasDerivAt (fun u => ((β * q u ^ (β - 1) * q1 u : ℝ) : ℂ))
        (((β * (β - 1) * q s ^ (β - 2) * q1 s ^ 2 + β * q s ^ (β - 1) * q2 s) : ℝ) : ℂ) s :=
      (((hqp1.const_mul β).mul (hdq1 s)).ofReal_comp).congr_deriv (by push_cast; ring)
    have hterm1 := hcoeff1.mul (hzpow_d (2 * m) s hs)
    have hcoeff2 : HasDerivAt (fun u => ((q u ^ β : ℝ) : ℂ))
        ((β * q s ^ (β - 1) * q1 s : ℝ) : ℂ) s :=
      (((hdq s).rpow_const (p := β) (Or.inl hqp.ne')).ofReal_comp).congr_deriv (by push_cast; ring)
    have hsub2 := ((hzpow_d (2 * m - 1) s hs).const_mul (2 * (m : ℂ))).mul (hdz1 s)
    have hterm2 := hcoeff2.mul hsub2
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp only [F2, Pi.mul_apply]
    have hm1 : (2 * m - 1 - 1 : ℤ) = 2 * m - 2 := by ring
    have hm2 : ((2 * m - 1 : ℤ) : ℂ) = 2 * (m : ℂ) - 1 := by push_cast; ring
    have hm3 : ((2 * m : ℤ) : ℂ) = 2 * (m : ℂ) := by push_cast; ring
    rw [hm1, hm2, hm3]; push_cast; ring
  have hF2_le : ∀ s, |s| ≤ δ → ‖F2 s‖ ≤ C := by
    intro s hs
    rcases hA_bnd s hs θ with ⟨hz1_lb, hz2_ub⟩
    rcases hq_pos s hs with ⟨hq1_lb, hq2_ub⟩
    have hβ0 : |β| ≤ B := by
      have : |-(μ / 2) - (m : ℝ)| ≤ 1 + |(m : ℝ)| := by
        calc |-(μ / 2) - (m : ℝ)| ≤ |-(μ / 2)| + |(m : ℝ)| := abs_sub _ _
          _ = |μ / 2| + |(m : ℝ)| := by rw [abs_neg]
          _ ≤ 1 + |(m : ℝ)| := by rw [abs_of_pos (by linarith [hμ.1])]; linarith [hμ.2]
      dsimp [B]; linarith
    have hβ1 : |β - 1| ≤ B := by
      have : |-(μ / 2) - (m : ℝ) - 1| ≤ 2 + |(m : ℝ)| := by
        calc |-(μ / 2) - (m : ℝ) - 1| ≤ |-(μ / 2) - (m : ℝ)| + 1 := by
              simpa using abs_sub (-(μ / 2) - (m : ℝ)) (1 : ℝ)
          _ ≤ |μ / 2| + |(m : ℝ)| + 1 := by linarith [abs_sub (-(μ / 2)) (m : ℝ), abs_neg (μ / 2)]
          _ ≤ 2 + |(m : ℝ)| := by rw [abs_of_pos (by linarith [hμ.1])]; linarith [hμ.2]
      dsimp [B]; linarith
    have hβ2 : |β - 2| ≤ B := by
      have : |-(μ / 2) - (m : ℝ) - 2| ≤ 3 + |(m : ℝ)| := by
        calc |-(μ / 2) - (m : ℝ) - 2| ≤ |-(μ / 2) - (m : ℝ)| + 2 := by
              simpa using abs_sub (-(μ / 2) - (m : ℝ)) (2 : ℝ)
          _ ≤ |μ / 2| + |(m : ℝ)| + 2 := by linarith [abs_sub (-(μ / 2)) (m : ℝ), abs_neg (μ / 2)]
          _ ≤ 3 + |(m : ℝ)| := by rw [abs_of_pos (by linarith [hμ.1])]; linarith [hμ.2]
      dsimp [B]; linarith
    have hqp_b : ∀ γ : ℝ, |γ| ≤ B → |q s ^ γ| ≤ P4 := fun γ hγ => by
      rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) γ)]
      exact (rpow_bound_half_two hq1_lb hq2_ub).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ)
    have hzp_b : ∀ k : ℤ, k.natAbs ≤ 2 * m.natAbs + 2 → ‖(z s) ^ k‖ ≤ Z4 := by
      intro k hk
      rw [norm_zpow]
      have h1 : ‖z s‖ ^ k ≤ (2 : ℝ) ^ k.natAbs := by
        cases k with
        | ofNat n =>
          simp only [Int.ofNat_eq_coe, zpow_natCast, Int.natAbs_natCast]
          exact pow_le_pow_left₀ (norm_nonneg _) hz2_ub n
        | negSucc n =>
          simp only [zpow_negSucc, Int.natAbs_negSucc]
          rw [← inv_pow]
          have : ‖z s‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          exact pow_le_pow_left₀ (by positivity) this (n + 1)
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hk)
    have hz1_b : ‖z1 s‖ ≤ 2 * M₁ := hM₁_le s hs θ
    have hz2_b : ‖z2 s‖ ≤ 2 * M₂ := hM₂_le s hs θ
    have hq1_b : |q1 s| ≤ Q₁ := by
      have hre : |(z s).re * (z1 s).re| ≤ ‖z s‖ * ‖z1 s‖ := by
        rw [abs_mul]; exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
          (abs_nonneg _) (norm_nonneg _)
      have him : |(z s).im * (z1 s).im| ≤ ‖z s‖ * ‖z1 s‖ := by
        rw [abs_mul]; exact mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
          (abs_nonneg _) (norm_nonneg _)
      have hmul : ‖z s‖ * ‖z1 s‖ ≤ 2 * (2 * M₁) :=
        mul_le_mul hz2_ub hz1_b (norm_nonneg _) (by norm_num)
      have habs : |(z s).re * (z1 s).re + (z s).im * (z1 s).im| ≤ 8 * M₁ :=
        (abs_add_le _ _).trans (by linarith [hre, him, hmul])
      dsimp [q1, Q₁]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hq2_b : |q2 s| ≤ Q₂ := by
      have h1 : (z1 s).re ^ 2 + (z1 s).im ^ 2 = ‖z1 s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h1b : ‖z1 s‖ ^ 2 ≤ 4 * M₁ ^ 2 := by
        calc ‖z1 s‖ ^ 2 ≤ (2 * M₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz1_b 2
          _ = 4 * M₁ ^ 2 := by ring
      have h2 : |(z s).re * (z2 s).re| ≤ 2 * (2 * M₂) := by
        rw [abs_mul]
        exact (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
          (abs_nonneg _) (norm_nonneg _)).trans
          (mul_le_mul hz2_ub hz2_b (norm_nonneg _) (by norm_num))
      have h3 : |(z s).im * (z2 s).im| ≤ 2 * (2 * M₂) := by
        rw [abs_mul]
        exact (mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
          (abs_nonneg _) (norm_nonneg _)).trans
          (mul_le_mul hz2_ub hz2_b (norm_nonneg _) (by norm_num))
      have hsum : |(z1 s).re ^ 2 + (z s).re * (z2 s).re + (z1 s).im ^ 2 + (z s).im * (z2 s).im| ≤
          4 * M₁ ^ 2 + 8 * M₂ := by
        rw [show (z1 s).re ^ 2 + (z s).re * (z2 s).re + (z1 s).im ^ 2 + (z s).im * (z2 s).im =
          ((z1 s).re ^ 2 + (z1 s).im ^ 2) + ((z s).re * (z2 s).re + (z s).im * (z2 s).im) by ring, h1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith [abs_add_le ((z s).re * (z2 s).re) ((z s).im * (z2 s).im)]
      dsimp [q2, Q₂]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hm_b : ‖(2 * (m : ℂ))‖ ≤ 2 * B := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast]
      dsimp [B]; linarith
    have hm1_b : ‖(2 * (m : ℂ) - 1)‖ ≤ 2 * B := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast, norm_one]
      dsimp [B]; linarith
    have hB0 : 0 ≤ B := by positivity
    have hP0 : 0 ≤ P4 := by positivity
    have hZ0 : 0 ≤ Z4 := by positivity
    have ht1 : ‖(((β * (β - 1) * q s ^ (β - 2) * q1 s ^ 2 + β * q s ^ (β - 1) * q2 s) : ℝ) : ℂ) *
        (z s) ^ (2 * m)‖ ≤ (B * B * P4 * Q₁ ^ 2 + B * P4 * Q₂) * Z4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ (hzp_b (2 * m) (by omega)) (norm_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_pow]
        have h12 : |β| * |β - 1| ≤ B * B := mul_le_mul hβ0 hβ1 (abs_nonneg _) hB0
        have h123 : |β| * |β - 1| * |q s ^ (β - 2)| ≤ B * B * P4 :=
          mul_le_mul h12 (hqp_b _ hβ2) (abs_nonneg _) (by positivity)
        exact mul_le_mul h123 (pow_le_pow_left₀ (abs_nonneg _) hq1_b 2) (by positivity)
          (by positivity)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hβ0 (hqp_b _ hβ1) (abs_nonneg _) hB0) hq2_b
          (abs_nonneg _) (by positivity)
    have ht2 : ‖2 * ((β * q s ^ (β - 1) * q1 s : ℝ) : ℂ) *
        ((2 * (m : ℂ)) * (z s) ^ (2 * m - 1) * z1 s)‖ ≤
        2 * (B * P4 * Q₁) * (2 * B * Z4 * (2 * M₁)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, norm_mul, norm_mul]
      have ha : 2 * (|β| * |q s ^ (β - 1)| * |q1 s|) ≤ 2 * (B * P4 * Q₁) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hβ0 (hqp_b _ hβ1) (abs_nonneg _) hB0) hq1_b
            (abs_nonneg _) (by positivity)) (by norm_num)
      have hb : ‖2 * (m : ℂ)‖ * ‖z s ^ (2 * m - 1)‖ * ‖z1 s‖ ≤ 2 * B * Z4 * (2 * M₁) :=
        mul_le_mul (mul_le_mul hm_b (hzp_b (2 * m - 1) (by omega)) (norm_nonneg _) (by positivity))
          hz1_b (norm_nonneg _) (by positivity)
      exact mul_le_mul ha hb (by positivity) (by positivity)
    have ht3 : ‖((q s ^ β : ℝ) : ℂ) *
        ((2 * (m : ℂ)) * (2 * (m : ℂ) - 1) * (z s) ^ (2 * m - 2) * (z1 s) ^ 2 +
         (2 * (m : ℂ)) * (z s) ^ (2 * m - 1) * z2 s)‖ ≤
        P4 * (4 * B * B * Z4 * (2 * M₁) ^ 2 + 2 * B * Z4 * (2 * M₂)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hqp_b _ hβ0) ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _) hP0
      · rw [norm_mul, norm_mul, norm_mul, norm_pow]
        have h1 : ‖2 * (m : ℂ)‖ * ‖2 * (m : ℂ) - 1‖ ≤ 4 * B * B := by
          calc ‖2 * (m : ℂ)‖ * ‖2 * (m : ℂ) - 1‖ ≤ (2 * B) * (2 * B) :=
                mul_le_mul hm_b hm1_b (norm_nonneg _) (by positivity)
            _ = 4 * B * B := by ring
        exact mul_le_mul (mul_le_mul h1 (hzp_b (2 * m - 2) (by omega)) (norm_nonneg _)
          (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hz1_b 2) (by positivity) (by positivity)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hm_b (hzp_b (2 * m - 1) (by omega)) (norm_nonneg _)
          (by positivity)) hz2_b (norm_nonneg _) (by positivity)
    dsimp [F2, C]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith)
  have hF1_lip : ∀ s, |s| ≤ δ → ‖F1 s - F1 0‖ ≤ C * |s| := by
    intro s hs
    have hsub : ∀ u ∈ Set.Icc (-|s|) |s|, |u| ≤ δ := fun u hu =>
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F1) (f' := F2) (s := Set.Icc (-|s|) |s|) (C := C)
      (fun u hu => (hdF1 u (hsub u hu)).hasDerivWithinAt)
      (fun u hu => hF2_le u (hsub u hu))
      (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg s), abs_nonneg s⟩ ⟨neg_abs_le s, le_abs_self s⟩
    rwa [sub_zero, Real.norm_eq_abs] at hmv
  have hF_taylor : ‖F t - F 0 - (t : ℂ) * F1 0‖ ≤ C * |t| ^ 2 := by
    let G : ℝ → ℂ := fun s => F s - (s : ℂ) * F1 0
    have hsub : ∀ u ∈ Set.Icc (-|t|) |t|, |u| ≤ δ := fun u hu =>
      abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdG : ∀ u ∈ Set.Icc (-|t|) |t|, HasDerivWithinAt G (F1 u - F1 0) (Set.Icc (-|t|) |t|) u :=
      fun u hu => ((hdF u (hsub u hu)).sub
        (((hasDerivAt_id u).ofReal_comp.mul_const (F1 0)).congr_deriv (by simp))).hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdG
      (fun u hu => (hF1_lip u (hsub u hu)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hC0))
      (convex_Icc _ _) ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
    have hG0 : G t - G 0 = F t - F 0 - (t : ℂ) * F1 0 := by dsimp [G]; ring
    rw [hG0, sub_zero, Real.norm_eq_abs] at hmv
    simpa only [abs_abs, sq, mul_assoc] using hmv
  have hFt : actC μ (slExp (t • X)) (@fourier Real.pi m) (θ : P) = F t := by
    have hAt_det : (A t).det = 1 := by
      have heqA : A t = NormedSpace.exp (((-t) • X).1) := by
        dsimp only [A]; congr 1; simp [neg_smul, smul_neg]
      rw [heqA]; exact exp_sl2_det ((-t) • X)
    have hinv : (slExp (t • X))⁻¹ = ⟨A t, hAt_det⟩ := by
      symm; apply mul_left_cancel (a := slExp (t • X)); rw [mul_inv_cancel]; apply Subtype.ext
      change NormedSpace.exp (t • X.1) * NormedSpace.exp (t • (-X.1)) = 1
      have hcm : Commute (t • X.1) (t • (-X.1)) := (Commute.refl X.1).neg_right.smul_left t |>.smul_right t
      have h0 := (NormedSpace.exp_add_of_commute hcm).symm
      rwa [show t • X.1 + t • (-X.1) = 0 by simp, NormedSpace.exp_zero] at h0
    rw [actC_fourier, hinv]
    change ((‖z t‖ ^ (-μ) : ℝ) : ℂ) * (z t / (‖z t‖ : ℂ)) ^ (2 * m) =
      (((‖z t‖ ^ 2) ^ β : ℝ) : ℂ) * (z t) ^ (2 * m)
    have hr : 0 < ‖z t‖ := by linarith [(hA_bnd t ht θ).1]
    rw [div_zpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast,
      ← Real.rpow_natCast (‖z t‖) 2, ← Real.rpow_mul hr.le]
    have hexp : ‖z t‖ ^ (-μ) = ‖z t‖ ^ ((2 : ℝ) * β) * ‖z t‖ ^ ((2 * m : ℤ) : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1; dsimp [β]; push_cast; ring
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hexp, Complex.ofReal_mul, mul_assoc]
    congr 1
    have hne : ((‖z t‖ ^ ((2 * m : ℤ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
    exact mul_div_cancel₀ ((z t) ^ (2 * m)) hne
  have hF0 : @fourier Real.pi m (θ : P) = F 0 := by
    have hz0 : z 0 = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [z, A, NormedSpace.exp_zero, vecC_one]
    have hq0 : q 0 = 1 := by simp [q, hz0, Complex.norm_exp_ofReal_mul_I]
    simp only [F, hq0, Real.one_rpow, Complex.ofReal_one, one_mul, hz0, ← Complex.exp_int_mul,
      fourier_pi_coe]
    congr 1; push_cast; ring
  have hF10 : infC (θ : P) = F1 0 := by
    have hz0 : z 0 = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [z, A]; rw [zero_smul, NormedSpace.exp_zero, vecC_one]
    have hq0 : q 0 = 1 := by
      dsimp only [q]; rw [hz0, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hz10 : z1 0 = vecC (-X.1) θ := by
      dsimp only [z1, A]; rw [zero_smul, NormedSpace.exp_zero, one_mul]
    have hq10 : q1 0 = 2 * ((Complex.exp ((θ : ℂ) * Complex.I)).re * (vecC (-X.1) θ).re +
        (Complex.exp ((θ : ℂ) * Complex.I)).im * (vecC (-X.1) θ).im) := by
      dsimp only [q1]; rw [hz0, hz10]
    have hbase := uniform_deriv_eB_val m X μ θ
    dsimp only [F1, infC, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [hq0, Real.one_rpow, Real.one_rpow, mul_one, Complex.ofReal_one, one_mul, hz0, hz10, hq10]
    exact hbase
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hFt, hF0, hF10]
  have hrew : ((t⁻¹ : ℝ) : ℂ) * (F t - F 0) - F1 0 =
      ((t⁻¹ : ℝ) : ℂ) * (F t - F 0 - (t : ℂ) * F1 0) := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; field_simp [htC]
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  calc |t|⁻¹ * ‖F t - F 0 - (t : ℂ) * F1 0‖
    _ ≤ |t|⁻¹ * (C * |t| ^ 2) :=
        mul_le_mul_of_nonneg_left hF_taylor (inv_nonneg.mpr (abs_nonneg t))
    _ = C * |t| := by have ha : |t| ≠ 0 := abs_ne_zero.mpr ht0; field_simp [ha]

/-! ### Part 3: Smooth vectors, `ℓ²`-direct sum `V`, subquotient classification, and disproof -/

/-- Finite Fourier combinations over a mode set `F`, with coefficients indexed by `n : ℕ`. -/
def stepModes (F : Finset ℤ) : Finset ℤ :=
  F ∪ F.image (fun m => m + 1) ∪ F.image (fun m => m - 1)

def stepCoeff (μf : ℕ → ℝ) (X : sl2) (F : Finset ℤ) (c : ℤ → ℕ → ℂ) (k : ℤ) (n : ℕ) : ℂ :=
  let cJ : ℂ := ((X.1 1 0 - X.1 0 1) / 2 : ℝ)
  let cH : ℂ := (X.1 0 0 : ℝ)
  let cS : ℂ := ((X.1 0 1 + X.1 1 0) / 2 : ℝ)
  (if k ∈ F then c k n * (cJ * (-2 * (k : ℂ) * Complex.I)) else 0) +
  (if k - 1 ∈ F then
    c (k - 1) n * ((cH - Complex.I * cS) * (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2))
   else 0) +
  (if k + 1 ∈ F then
    c (k + 1) n * ((cH + Complex.I * cS) * (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2))
   else 0)

lemma stepCoeff_sum (μf : ℕ → ℝ) (X : sl2) (F : Finset ℤ) (c : ℤ → ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ stepModes F, stepCoeff μf X F c k n • eB k =
      ∑ m ∈ F, c m n • infBasis (μf n) X m := by
  classical
  let S : Finset ℤ := stepModes F
  have hmem0 : ∀ m ∈ F, m ∈ S := fun m hm =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hm)
  have hmem1 : ∀ m ∈ F, m + 1 ∈ S := fun m hm =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
  have hmem2 : ∀ m ∈ F, m - 1 ∈ S := fun m hm =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  simp only [stepCoeff, add_smul, Finset.sum_add_distrib]
  have hs0 : ∑ k ∈ S, (if k ∈ F then
      c k n * ((((X.1 1 0 - X.1 0 1) / 2 : ℝ) : ℂ) * (-2 * (k : ℂ) * Complex.I)) else 0) • eB k =
      ∑ m ∈ F, c m n • (((((X.1 1 0 - X.1 0 1) / 2 : ℝ) : ℂ) *
        (-2 * (m : ℂ) * Complex.I)) • eB m) := by
    have : ∀ m ∈ F, m ∈ S := hmem0
    have hite : ∀ k : ℤ, (if k ∈ F then c k n * ((((X.1 1 0 - X.1 0 1) / 2 : ℝ) : ℂ) * (-2 * (k : ℂ) * Complex.I)) else 0) • eB k =
        if k ∈ F then (c k n * ((((X.1 1 0 - X.1 0 1) / 2 : ℝ) : ℂ) * (-2 * (k : ℂ) * Complex.I))) • eB k else 0 :=
      fun k => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    have hf : S.filter (fun k => k ∈ F) = F := by
      ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hmem0 k h, h⟩⟩
    simp [hf, smul_smul]
  have hs1 : ∑ k ∈ S, (if k - 1 ∈ F then
      c (k - 1) n * (((((X.1 0 0 : ℝ) : ℂ) - Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
        (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2))) else 0) • eB k =
      ∑ m ∈ F, c m n • ((((((X.1 0 0 : ℝ) : ℂ) -
        Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
        (((μf n : ℂ) + 2 * (m : ℂ)) / 2))) • eB (m + 1)) := by
    have hf1 : ∑ k ∈ S, (if k - 1 ∈ F then
        c (k - 1) n * (((((X.1 0 0 : ℝ) : ℂ) - Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
          (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2))) else 0) • eB k =
        ∑ k ∈ S.filter (fun k => k - 1 ∈ F),
          (c (k - 1) n * (((((X.1 0 0 : ℝ) : ℂ) - Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
            (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2)))) • eB k := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hf1]
    refine Finset.sum_bij' (fun k _ => k - 1) (fun m _ => m + 1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun m hm => Finset.mem_filter.mpr ⟨hmem1 m hm, by simpa using hm⟩)
      (fun k _ => by ring) (fun m _ => by ring)
      (fun k _ => by simp only [sub_add_cancel, smul_smul])
  have hs2 : ∑ k ∈ S, (if k + 1 ∈ F then
      c (k + 1) n * (((((X.1 0 0 : ℝ) : ℂ) + Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
        (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2))) else 0) • eB k =
      ∑ m ∈ F, c m n • ((((((X.1 0 0 : ℝ) : ℂ) +
        Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
        (((μf n : ℂ) - 2 * (m : ℂ)) / 2))) • eB (m - 1)) := by
    have hf2 : ∑ k ∈ S, (if k + 1 ∈ F then
        c (k + 1) n * (((((X.1 0 0 : ℝ) : ℂ) + Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
          (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2))) else 0) • eB k =
        ∑ k ∈ S.filter (fun k => k + 1 ∈ F),
          (c (k + 1) n * (((((X.1 0 0 : ℝ) : ℂ) + Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
            (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2)))) • eB k := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hf2]
    refine Finset.sum_bij' (fun k _ => k + 1) (fun m _ => m - 1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun m hm => Finset.mem_filter.mpr ⟨hmem2 m hm, by simpa using hm⟩)
      (fun k _ => by ring) (fun m _ => by ring)
      (fun k _ => by simp only [add_sub_cancel_right, smul_smul])
  change _ = ∑ m ∈ F, c m n • infBasis (μf n) X m
  rw [hs0, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [infBasis, smul_add]

lemma stepCoeff_summable {μf : ℕ → ℝ} (hμf : ∀ n, μf n ∈ Set.Ioo (0 : ℝ) 1)
    (X : sl2) (F : Finset ℤ) {c : ℤ → ℕ → ℂ}
    (hc : ∀ m ∈ F, Summable (fun n : ℕ => ‖c m n‖ ^ 2)) (k : ℤ) :
    Summable (fun n : ℕ => ‖stepCoeff μf X F c k n‖ ^ 2) := by
  have hterm : ∀ (m : ℤ) (a : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ n, ‖a n‖ ≤ M) →
      Summable (fun n : ℕ => ‖if m ∈ F then c m n * a n else 0‖ ^ 2) := by
    intro m a M hM ha
    by_cases hm : m ∈ F
    · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((hc m hm).mul_right (M ^ 2))
      simp only [if_pos hm, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2) (sq_nonneg _)
    · simp [if_neg hm]
  let cJ : ℂ := ((X.1 1 0 - X.1 0 1) / 2 : ℝ)
  let cH : ℂ := (X.1 0 0 : ℝ)
  let cS : ℂ := ((X.1 0 1 + X.1 1 0) / 2 : ℝ)
  have hs0 := hterm k (fun _ => cJ * (-2 * (k : ℂ) * Complex.I))
    ‖cJ * (-2 * (k : ℂ) * Complex.I)‖ (norm_nonneg _) (fun _ => le_rfl)
  have hb1 : ∀ n, ‖(cH - Complex.I * cS) * (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2)‖ ≤
      ‖cH - Complex.I * cS‖ * (1 + 2 * ‖((k - 1 : ℤ) : ℂ)‖) := fun n => by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, Complex.norm_ofNat]
    have hn : ‖(μf n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hμf n).1]; exact (hμf n).2.le
    have hna : ‖(μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)‖ ≤ 1 + 2 * ‖((k - 1 : ℤ) : ℂ)‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat]; exact add_le_add hn le_rfl)
    linarith [norm_nonneg ((k - 1 : ℤ) : ℂ)]
  have hb2 : ∀ n, ‖(cH + Complex.I * cS) * (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2)‖ ≤
      ‖cH + Complex.I * cS‖ * (1 + 2 * ‖((k + 1 : ℤ) : ℂ)‖) := fun n => by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, Complex.norm_ofNat]
    have hn : ‖(μf n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hμf n).1]; exact (hμf n).2.le
    have hns : ‖(μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)‖ ≤ 1 + 2 * ‖((k + 1 : ℤ) : ℂ)‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat]; exact add_le_add hn le_rfl)
    linarith [norm_nonneg ((k + 1 : ℤ) : ℂ)]
  have hs1 := hterm (k - 1) _ _ (by positivity) hb1
  have hs2 := hterm (k + 1) _ _ (by positivity) hb2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (((hs0.add hs1).add hs2).mul_left 3)
  simp only [stepCoeff]
  have hle := (norm_add_le
    ((if k ∈ F then c k n * (cJ * (-2 * (k : ℂ) * Complex.I)) else 0) +
     (if k - 1 ∈ F then c (k - 1) n * ((cH - Complex.I * cS) *
       (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2)) else 0))
    (if k + 1 ∈ F then c (k + 1) n * ((cH + Complex.I * cS) *
      (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2)) else 0)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  set x0 := ‖if k ∈ F then c k n * (cJ * (-2 * (k : ℂ) * Complex.I)) else 0‖
  set x1 := ‖if k - 1 ∈ F then c (k - 1) n * ((cH - Complex.I * cS) *
    (((μf n : ℂ) + 2 * ((k - 1 : ℤ) : ℂ)) / 2)) else 0‖
  set x2 := ‖if k + 1 ∈ F then c (k + 1) n * ((cH + Complex.I * cS) *
    (((μf n : ℂ) - 2 * ((k + 1 : ℤ) : ℂ)) / 2)) else 0‖
  have h3 : (x0 + x1 + x2) ^ 2 ≤ 3 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
    nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2)]
  have hnn : 0 ≤ x0 + x1 + x2 := by positivity
  have hsq1 : ‖stepCoeff μf X F c k n‖ ^ 2 ≤ (x0 + x1 + x2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact hsq1.trans h3

def wordState (μf : ℕ → ℝ) (F₀ : Finset ℤ) (c₀ : ℤ → ℕ → ℂ) :
    List sl2 → Finset ℤ × (ℤ → ℕ → ℂ)
  | [] => (F₀, c₀)
  | X :: w =>
      let p := wordState μf F₀ c₀ w
      (stepModes p.1, stepCoeff μf X p.1 p.2)

lemma wordState_summable {μf : ℕ → ℝ} (hμf : ∀ n, μf n ∈ Set.Ioo (0 : ℝ) 1)
    (F₀ : Finset ℤ) {c₀ : ℤ → ℕ → ℂ}
    (hc₀ : ∀ m ∈ F₀, Summable (fun n : ℕ => ‖c₀ m n‖ ^ 2)) (w : List sl2) :
    ∀ m ∈ (wordState μf F₀ c₀ w).1,
      Summable (fun n : ℕ => ‖(wordState μf F₀ c₀ w).2 m n‖ ^ 2) := by
  induction w with
  | nil => exact hc₀
  | cons X w ih =>
    intro m _
    exact stepCoeff_summable hμf X (wordState μf F₀ c₀ w).1 ih m

/-! #### The `ℓ²`-direct sum `V = lp (fun _ : ℕ => H0) 2` with `μ_n = 1 / (n + 2)` -/

def μSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma μSeq_mem (n : ℕ) : μSeq n ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨by unfold μSeq; positivity, ?_⟩
  unfold μSeq; rw [div_lt_one (by positivity)]; linarith

lemma μSeq_strictAnti : StrictAnti μSeq := fun _ _ h => by
  unfold μSeq
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 2)

abbrev VSpace := lp (fun _ : ℕ => H0) 2

lemma memℓp_two_iff (f : ℕ → H0) : Memℓp f 2 ↔ Summable (fun n : ℕ => ‖f n‖ ^ 2) := by
  simpa using memℓp_gen_iff (p := (2 : ENNReal)) (by norm_num) (f := f)

lemma vspace_norm_sq (v : VSpace) : ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  have hs := lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) v
  simpa using hs.tsum_eq.symm

lemma vspace_hasSum_norm_sq (v : VSpace) : HasSum (fun n : ℕ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) v

def vAct (g : SL2R) (v : VSpace) : VSpace :=
  ⟨fun n => actL2 (μSeq n) g (v n), (memℓp_two_iff _).mpr <|
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => by
        have h := actL2_norm_le (μSeq_mem n) g (v n)
        have h0 : 0 ≤ matBnd g.1 := by linarith [one_le_matBnd g]
        nlinarith [norm_nonneg (actL2 (μSeq n) g (v n)), norm_nonneg (v n)])
      (((memℓp_two_iff _).mp v.2).mul_left (matBnd g.1 ^ 2))⟩

local instance instVSpaceSMul : SMul SL2R VSpace := ⟨vAct⟩

lemma vspace_smul_apply (g : SL2R) (v : VSpace) (n : ℕ) :
    (g • v) n = actL2 (μSeq n) g (v n) := rfl

lemma vspace_smul_norm_le (g : SL2R) (v : VSpace) : ‖g • v‖ ≤ matBnd g.1 * ‖v‖ := by
  have hM0 : 0 ≤ matBnd g.1 := by linarith [one_le_matBnd g]
  have hsq : ‖g • v‖ ^ 2 ≤ (matBnd g.1 * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le (fun n => by
      simp only [vspace_smul_apply]
      have h := actL2_norm_le (μSeq_mem n) g (v n)
      nlinarith [norm_nonneg (actL2 (μSeq n) g (v n)), norm_nonneg (v n)])
      (vspace_hasSum_norm_sq (g • v))
      ((vspace_hasSum_norm_sq v).mul_left (matBnd g.1 ^ 2))
  nlinarith [norm_nonneg (g • v), mul_nonneg hM0 (norm_nonneg v)]

local instance instVSpaceMulAction : DistribMulAction SL2R VSpace where
  one_smul v := lp.ext (funext fun n => actL2_one (μSeq_mem n) (v n))
  mul_smul g₁ g₂ v := lp.ext (funext fun n => actL2_mul (μSeq_mem n) g₁ g₂ (v n))
  smul_zero g := by ext n; simp [vspace_smul_apply]
  smul_add g u v := by ext n; simp [vspace_smul_apply, map_add]

local instance instVSpaceSMulComm : SMulCommClass SL2R ℂ VSpace where
  smul_comm g c v := by ext n; simp [vspace_smul_apply, map_smul]

lemma actL2_continuous_orbit {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (u : H0) :
    Continuous (fun g : SL2R => actL2 μ g u) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have h1 : ContinuousAt (fun p : SL2R × H0 => actL2 μ p.1 p.2) (g₀, u) :=
    (continuous_smul_H0 hμ).continuousAt
  have h2 : ContinuousAt (fun g : SL2R => (g, u)) g₀ :=
    ContinuousAt.prodMk continuousAt_id continuousAt_const
  exact ContinuousAt.comp (f := fun g : SL2R => (g, u)) h1 h2

local instance instVSpaceContinuousSMul : ContinuousSMul SL2R VSpace where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, v₀⟩
    have hM_cont : Continuous (fun g : SL2R => matBnd g.1) := by unfold matBnd; fun_prop
    have horbit : ContinuousAt (fun g : SL2R => g • v₀) g₀ := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let M : ℝ := matBnd g₀.1 + 1
      have hMpos : 0 < M := by linarith [one_le_matBnd g₀]
      have hp2 : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
      have hs := lp.hasSum_single (p := (2 : ENNReal)) hp2 v₀
      rcases Metric.tendsto_nhds.mp hs (ε / (4 * M)) (by positivity) |>.exists_mem with
        ⟨_, hmem, hsub⟩
      rcases Filter.mem_atTop_sets.mp hmem with ⟨F, hF⟩
      let w : VSpace := ∑ n ∈ F, lp.single 2 n (v₀ n)
      have hvw : ‖v₀ - w‖ < ε / (4 * M) := by
        have := hsub F (hF F le_rfl)
        rwa [dist_eq_norm, norm_sub_rev] at this
      have hw_cont : ContinuousAt (fun g : SL2R => g • w) g₀ := by
        have heq : (fun g : SL2R => g • w) =
            fun g : SL2R => ∑ n ∈ F, lp.single 2 n (actL2 (μSeq n) g (v₀ n)) := by
          funext g; apply lp.ext; funext n
          simp only [w, Finset.smul_sum, lp.coeFn_sum, Finset.sum_apply, vspace_smul_apply,
            lp.single_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkn : n = k <;> simp [hkn]
        rw [heq]
        refine tendsto_finset_sum F fun n _ => ?_
        have hsn : Continuous (fun u : H0 => (lp.single 2 n u : VSpace)) :=
          (lp.isometry_single (E := fun _ : ℕ => H0) (p := 2) n).continuous
        exact (hsn.comp (actL2_continuous_orbit (μSeq_mem n) (v₀ n))).continuousAt
      have hn1 : {g : SL2R | matBnd g.1 < M} ∈ 𝓝 g₀ :=
        hM_cont.continuousAt.preimage_mem_nhds
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp [M]; linarith))
      have hn2 : {g : SL2R | dist (g • w) (g₀ • w) < ε / 3} ∈ 𝓝 g₀ :=
        Metric.tendsto_nhds.mp hw_cont (ε / 3) (by positivity)
      filter_upwards [Filter.inter_mem hn1 hn2] with g ⟨hgM, hgw⟩
      change matBnd g.1 < M at hgM
      change dist (g • w) (g₀ • w) < ε / 3 at hgw
      rw [dist_eq_norm] at hgw ⊢
      have hsplit : g • v₀ - g₀ • v₀ = g • (v₀ - w) + (g • w - g₀ • w) - g₀ • (v₀ - w) := by
        simp only [smul_sub]; abel
      have hb1 : ‖g • (v₀ - w)‖ ≤ ε / 4 := by
        calc ‖g • (v₀ - w)‖ ≤ M * (ε / (4 * M)) :=
              (vspace_smul_norm_le g _).trans
                (mul_le_mul hgM.le hvw.le (norm_nonneg _) hMpos.le)
          _ = ε / 4 := by field_simp [hMpos.ne']
      have hb2 : ‖g₀ • (v₀ - w)‖ ≤ ε / 4 := by
        calc ‖g₀ • (v₀ - w)‖ ≤ M * (ε / (4 * M)) :=
              (vspace_smul_norm_le g₀ _).trans
                (mul_le_mul (by dsimp [M]; linarith) hvw.le (norm_nonneg _) hMpos.le)
          _ = ε / 4 := by field_simp [hMpos.ne']
      rw [hsplit]
      have := norm_sub_le (g • (v₀ - w) + (g • w - g₀ • w)) (g₀ • (v₀ - w))
      have := norm_add_le (g • (v₀ - w)) (g • w - g₀ • w)
      linarith
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := matBnd g₀.1 + 1
    have hMpos : 0 < M := by linarith [one_le_matBnd g₀]
    have hn1 : {g : SL2R | matBnd g.1 < M} ∈ 𝓝 g₀ :=
      hM_cont.continuousAt.preimage_mem_nhds
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp [M]; linarith))
    have hn2 : {g : SL2R | dist (g • v₀) (g₀ • v₀) < ε / 2} ∈ 𝓝 g₀ :=
      Metric.tendsto_nhds.mp horbit (ε / 2) (by positivity)
    filter_upwards [prod_mem_nhds (Filter.inter_mem hn1 hn2) (Metric.ball_mem_nhds v₀ (by positivity : 0 < ε / (2 * M)))] with ⟨g, v⟩ ⟨⟨hgM, hgv₀⟩, hv⟩
    change matBnd g.1 < M at hgM
    change dist (g • v₀) (g₀ • v₀) < ε / 2 at hgv₀
    change dist v v₀ < ε / (2 * M) at hv
    rw [dist_eq_norm] at hgv₀ hv ⊢
    have hsplit : g • v - g₀ • v₀ = g • (v - v₀) + (g • v₀ - g₀ • v₀) := by simp [smul_sub]
    have hb1 : ‖g • (v - v₀)‖ ≤ ε / 2 := by
      calc ‖g • (v - v₀)‖ ≤ M * (ε / (2 * M)) :=
            (vspace_smul_norm_le g _).trans
              (mul_le_mul hgM.le hv.le (norm_nonneg _) hMpos.le)
        _ = ε / 2 := by field_simp [hMpos.ne']
    rw [hsplit]
    linarith [norm_add_le (g • (v - v₀)) (g • v₀ - g₀ • v₀)]

def mkSingleMode (m : ℤ) (c : ℕ → ℂ) (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) : VSpace :=
  ⟨fun n => c n • eB m, (memℓp_two_iff _).mpr <| by
    have he : ∀ n, ‖c n • eB m‖ ^ 2 = ‖c n‖ ^ 2 := fun n => by
      rw [norm_smul, norm_eB m, mul_one]
    simpa only [he] using hc⟩

def mkFinModes (F : Finset ℤ) (c : ℤ → ℕ → ℂ)
    (hc : ∀ m ∈ F, Summable (fun n : ℕ => ‖c m n‖ ^ 2)) : VSpace :=
  ∑ m ∈ F.attach, mkSingleMode m.1 (c m.1) (hc m.1 m.2)

lemma mkFinModes_apply (F : Finset ℤ) (c : ℤ → ℕ → ℂ)
    (hc : ∀ m ∈ F, Summable (fun n : ℕ => ‖c m n‖ ^ 2)) (n : ℕ) :
    mkFinModes F c hc n = ∑ m ∈ F, c m n • eB m := by
  simp only [mkFinModes, lp.coeFn_sum, Finset.sum_apply, mkSingleMode]
  exact Finset.sum_attach F (fun m => c m n • eB m)

lemma hasInfAction_mkFinModes (F : Finset ℤ) (c : ℤ → ℕ → ℂ)
    (hc : ∀ m ∈ F, Summable (fun n : ℕ => ‖c m n‖ ^ 2)) (X : sl2) :
    OMA.S_mo_199129.HasInfAction slExp X (mkFinModes F c hc)
      (mkFinModes (stepModes F) (stepCoeff μSeq X F c)
        (fun k _ => stepCoeff_summable μSeq_mem X F hc k)) := by
  have hsingle : ∀ (m : ℤ) (d : ℕ → ℂ) (hd : Summable (fun n : ℕ => ‖d n‖ ^ 2)),
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (slExp (t • X) • mkSingleMode m d hd -
          mkSingleMode m d hd))
        (𝓝[≠] 0)
        (𝓝 ⟨fun n => d n • infBasis (μSeq n) X m, (memℓp_two_iff _).mpr <| by
          have := stepCoeff_summable μSeq_mem X {m}
            (c := fun _ => d) (fun _ _ => hd)
          have hsum : ∀ n, d n • infBasis (μSeq n) X m =
              ∑ k ∈ stepModes {m}, stepCoeff μSeq X {m} (fun _ => d) k n • eB k :=
            fun n => by simpa using (stepCoeff_sum μSeq X {m} (fun _ => d) n).symm
          have hv : Memℓp (fun n => mkFinModes (stepModes {m})
              (stepCoeff μSeq X {m} (fun _ => d)) (fun k _ => this k) n) 2 :=
            (mkFinModes (stepModes {m}) _ (fun k _ => this k)).2
          exact (memℓp_two_iff _).mp (by simpa only [mkFinModes_apply, ← hsum] using hv)⟩) := by
    intro m d hd
    rcases uniform_deriv_eB m X with ⟨δ, hδ, C, hC, hub⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let S : ℝ := Real.sqrt (∑' n : ℕ, ‖d n‖ ^ 2)
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    let K : ℝ := C * S + 1
    have hK : 0 < K := by positivity
    refine ⟨min δ (ε / K), lt_min hδ (by positivity), fun t ht0 htd => ?_⟩
    have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
    rw [Real.dist_eq, sub_zero] at htd
    have htδ : |t| ≤ δ := (lt_of_lt_of_le htd (min_le_left _ _)).le
    have htε : |t| < ε / K := lt_of_lt_of_le htd (min_le_right _ _)
    rw [dist_eq_norm]
    set diff : VSpace := _ - _
    have hsq : ‖diff‖ ^ 2 ≤ (C * S * |t|) ^ 2 := by
      have hle : ∀ n : ℕ, ‖diff n‖ ^ 2 ≤ (C * |t|) ^ 2 * ‖d n‖ ^ 2 := fun n => by
        have hdn : diff n = d n •
            (((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • X)) (eB m) - eB m) -
              infBasis (μSeq n) X m) := by
          simp only [diff, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
            vspace_smul_apply, mkSingleMode, map_smul, smul_sub, smul_comm ((t⁻¹ : ℝ) : ℂ) (d n)]
        rw [hdn, norm_smul, mul_pow, mul_comm (‖d n‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hub (μSeq n) (μSeq_mem n) t htne htδ) 2)
          (sq_nonneg _)
      have hts : ‖diff‖ ^ 2 ≤ (C * |t|) ^ 2 * ∑' n : ℕ, ‖d n‖ ^ 2 :=
        hasSum_le hle (vspace_hasSum_norm_sq diff) (hd.hasSum.mul_left ((C * |t|) ^ 2))
      have hS2 : S ^ 2 = ∑' n : ℕ, ‖d n‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
      calc ‖diff‖ ^ 2 ≤ (C * |t|) ^ 2 * ∑' n : ℕ, ‖d n‖ ^ 2 := hts
        _ = (C * S * |t|) ^ 2 := by rw [← hS2]; ring
    have hnorm : ‖diff‖ ≤ C * S * |t| :=
      le_of_sq_le_sq hsq (by positivity)
    calc ‖diff‖ ≤ C * S * |t| := hnorm
      _ ≤ K * |t| := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (abs_nonneg t)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left htε hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hsum_t := tendsto_finset_sum F.attach fun m _ => hsingle m.1 (c m.1) (hc m.1 m.2)
  have hfun : ∀ t : ℝ,
      (∑ m ∈ F.attach, ((t⁻¹ : ℝ) : ℂ) •
        (slExp (t • X) • mkSingleMode m.1 (c m.1) (hc m.1 m.2) -
          mkSingleMode m.1 (c m.1) (hc m.1 m.2))) =
      ((t⁻¹ : ℝ) : ℂ) • (slExp (t • X) • mkFinModes F c hc - mkFinModes F c hc) := fun t => by
    rw [mkFinModes, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  have hsum_t2 := hsum_t.congr hfun
  change Filter.Tendsto _ _ _
  convert hsum_t2 using 2
  apply lp.ext; funext n
  simp only [mkFinModes_apply, stepCoeff_sum, lp.coeFn_sum, Finset.sum_apply]
  exact (Finset.sum_attach F (fun m => c m n • infBasis (μSeq n) X m)).symm

lemma isSmoothVector_mkFinModes (F : Finset ℤ) (c : ℤ → ℕ → ℂ)
    (hc : ∀ m ∈ F, Summable (fun n : ℕ => ‖c m n‖ ^ 2)) :
    OMA.S_mo_199129.IsSmoothVector slExp (mkFinModes F c hc) := by
  let vec : List sl2 → VSpace := fun w =>
    mkFinModes (wordState μSeq F c w).1 (wordState μSeq F c w).2
      (wordState_summable μSeq_mem F hc w)
  refine ⟨fun w g => g • vec w, fun _ => rfl,
    fun w => continuous_smul.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : SL2R => vec w)),
    fun X w g => ?_⟩
  have h1 := hasInfAction_mkFinModes (wordState μSeq F c w).1 (wordState μSeq F c w).2
    (wordState_summable μSeq_mem F hc w) X
  have hg_cont : Continuous (fun u : VSpace => g • u) :=
    continuous_smul.comp (continuous_const.prodMk continuous_id)
  have h2 := (hg_cont.tendsto (vec (X :: w))).comp h1
  refine h2.congr fun t => ?_
  dsimp only [Function.comp_apply, vec]
  rw [smul_comm g ((t⁻¹ : ℝ) : ℂ), smul_sub, mul_smul]

lemma isSmoothVector_singleMode (m : ℤ) (c : ℕ → ℂ) (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) :
    OMA.S_mo_199129.IsSmoothVector slExp (mkSingleMode m c hc) := by
  have heq : mkSingleMode m c hc =
      mkFinModes {m} (fun _ => c) (fun _ _ => hc) := by
    ext n; simp [mkFinModes_apply, mkSingleMode]
  rw [heq]; exact isSmoothVector_mkFinModes _ _ _

lemma hasInfAction_singleMode (m : ℤ) (c : ℕ → ℂ) (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2))
    (X : sl2) (u : VSpace) (hu : ∀ n, u n = c n • infBasis (μSeq n) X m) :
    OMA.S_mo_199129.HasInfAction slExp X (mkSingleMode m c hc) u := by
  have heq : mkSingleMode m c hc = mkFinModes {m} (fun _ => c) (fun _ _ => hc) := by
    ext n; simp [mkFinModes_apply, mkSingleMode]
  have hueq : u = mkFinModes (stepModes {m}) (stepCoeff μSeq X {m} (fun _ => c))
      (fun k _ => stepCoeff_summable μSeq_mem X {m} (fun _ _ => hc) k) := by
    ext n; simp [mkFinModes_apply, stepCoeff_sum, hu n]
  rw [heq, hueq]
  exact hasInfAction_mkFinModes _ _ _ X

lemma closedGInv_infAction {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) {v u : VSpace} (hv : v ∈ U) (X : sl2)
    (hact : OMA.S_mo_199129.HasInfAction slExp X v u) : u ∈ U :=
  hU.1.mem_of_tendsto hact <| Filter.eventually_of_mem Filter.univ_mem fun t _ =>
    U.smul_mem _ (U.sub_mem (hU.2 _ v hv) hv)

/-! #### `K`-Fourier projection, Casimir eigenvalue separation, and subquotients -/

lemma closedGInv_projK {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (v : VSpace) (hv : v ∈ U) (m : ℤ) :
    mkSingleMode m (fun n => ⟪eB m, v n⟫_ℂ)
      (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun n => by
          have := norm_inner_le_norm (𝕜 := ℂ) (eB m) (v n)
          rw [norm_eB m, one_mul] at this
          exact sq_le_sq' (by linarith [norm_nonneg ⟪eB m, v n⟫_ℂ]) this)
        ((memℓp_two_iff _).mp v.2)) ∈ U := by
  set pm : VSpace := mkSingleMode m _ _
  let gFun : ℝ → VSpace := fun α =>
    (((Real.pi)⁻¹ : ℝ) : ℂ) • (Complex.exp (2 * (m : ℂ) * (α : ℂ) * Complex.I) • (rotSL α • v))
  have hrot_cont : Continuous rotSL := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop
  have hg_cont : Continuous gFun := by
    have hce : Continuous (fun α : ℝ => Complex.exp (2 * (m : ℂ) * (α : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (show Continuous (fun α : ℝ => 2 * (m : ℂ) * (α : ℂ) * Complex.I) by fun_prop)
    have hrv : Continuous (fun α : ℝ => rotSL α • v) :=
      continuous_smul.comp (hrot_cont.prodMk (continuous_const : Continuous fun _ : ℝ => v))
    exact (hce.smul hrv).const_smul ((Real.pi)⁻¹ : ℝ)
  let Ival : VSpace := ∫ α in (0 : ℝ)..Real.pi, gFun α
  have hI_mem : Ival ∈ U := by
    by_contra hnot
    have horth : ∀ w ∈ Uᗮ, ⟪w, Ival⟫_ℂ = 0 := by
      intro w hw
      let φ : VSpace →L[ℂ] ℂ := innerSL ℂ w
      have hcomm : φ Ival = ∫ α in (0 : ℝ)..Real.pi, φ (gFun α) :=
        (φ.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 Real.pi)).symm
      have h0 : ∀ α : ℝ, φ (gFun α) = 0 := fun α => by
        have hgm : gFun α ∈ U := U.smul_mem _ (U.smul_mem _ (hU.2 (rotSL α) v hv))
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal U w).mp hw _ hgm)
      change φ Ival = 0
      rw [hcomm]; simp [h0]
    have hmem : Ival ∈ Uᗮᗮ := (Submodule.mem_orthogonal Uᗮ Ival).mpr fun w hw => horth w hw
    haveI : CompleteSpace U := hU.1.completeSpace_coe
    rw [U.orthogonal_orthogonal] at hmem
    exact hnot hmem
  suffices hI_eq : Ival = pm by rwa [← hI_eq]
  have hcoord : ∀ n : ℕ,
      ∫ α in (0 : ℝ)..Real.pi, ⟪eB m, gFun α n⟫_ℂ = ⟪eB m, v n⟫_ℂ ∧
      ∀ k : ℤ, k ≠ m → ∫ α in (0 : ℝ)..Real.pi, ⟪eB k, gFun α n⟫_ℂ = 0 := by
    intro n
    have hinner_rot : ∀ (k : ℤ) (α : ℝ),
        ⟪eB k, actL2 (μSeq n) (rotSL α) (v n)⟫_ℂ =
          Complex.exp (-(2 * (k : ℂ) * (α : ℂ) * Complex.I)) * ⟪eB k, v n⟫_ℂ := by
      intro k α
      have hpol : ∀ x y : H0,
          ⟪actL2 (μSeq n) (rotSL (-α)) x, y⟫_ℂ = ⟪x, actL2 (μSeq n) (rotSL α) y⟫_ℂ := by
        intro x y
        let T : H0 →ₗᵢ[ℂ] H0 :=
          { (actL2 (μSeq n) (rotSL α)).toLinearMap with
            norm_map' := actL2_rotSL_norm (μSeq_mem n) α }
        have hinv : actL2 (μSeq n) (rotSL (-α)) x = actL2 (μSeq n) (rotSL (-α)) x := rfl
        have hTx : T (actL2 (μSeq n) (rotSL (-α)) x) = x := by
          change actL2 (μSeq n) (rotSL α) (actL2 (μSeq n) (rotSL (-α)) x) = x
          rw [← actL2_mul (μSeq_mem n), ← rotSL_add, add_neg_cancel]
          have h0 : rotSL 0 = 1 := by
            apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
          rw [h0, actL2_one (μSeq_mem n)]
        calc ⟪actL2 (μSeq n) (rotSL (-α)) x, y⟫_ℂ
          _ = ⟪T (actL2 (μSeq n) (rotSL (-α)) x), T y⟫_ℂ := (T.inner_map_map _ _).symm
          _ = ⟪x, actL2 (μSeq n) (rotSL α) y⟫_ℂ := by rw [hTx]; rfl
      rw [← hpol, actL2_rotSL_eB (μSeq_mem n), inner_smul_left]
      congr 1
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg, Complex.ofReal_neg]; ring
    have heval : ∀ k : ℤ,
        ∫ α in (0 : ℝ)..Real.pi, ⟪eB k, gFun α n⟫_ℂ =
          (if k = m then (1 : ℂ) else 0) * ⟪eB k, v n⟫_ℂ := by
      intro k
      have hfg : ∀ α : ℝ, ⟪eB k, gFun α n⟫_ℂ =
          ((((Real.pi)⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * ((m - k : ℤ) : ℂ) * (α : ℂ) * Complex.I)) * ⟪eB k, v n⟫_ℂ := by
        intro α
        simp only [gFun, lp.coeFn_smul, Pi.smul_apply, vspace_smul_apply, inner_smul_right,
          hinner_rot, ← mul_assoc]
        congr 1; rw [mul_assoc, ← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [hfg, intervalIntegral.integral_mul_const]
      congr 1
      by_cases hkm : k = m
      · subst hkm; simp [Real.pi_ne_zero, mul_inv_cancel₀ Real.pi_ne_zero]
      · rw [if_neg hkm]
        let c : ℂ := 2 * ((m - k : ℤ) : ℂ) * Complex.I
        have hc : c ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
          exact_mod_cast sub_ne_zero.mpr (Ne.symm hkm)
        have hd : ∀ α : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
            (Complex.exp (2 * ((m - k : ℤ) : ℂ) * (α : ℂ) * Complex.I)) α := fun α => by
          have h1 := (((hasDerivAt_id α).ofReal_comp.const_mul c).cexp).div_const c
          refine h1.congr_deriv ?_
          simp only [id_eq, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hc]; congr 1; dsimp [c]; ring
        have hint : ∫ α in (0 : ℝ)..Real.pi,
            Complex.exp (2 * ((m - k : ℤ) : ℂ) * (α : ℂ) * Complex.I) =
            Complex.exp (c * (Real.pi : ℂ)) / c - Complex.exp (c * 0) / c :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hd α)
            ((show Continuous (fun α : ℝ => Complex.exp (2 * ((m - k : ℤ) : ℂ) * (α : ℂ) * Complex.I)) by fun_prop).intervalIntegrable 0 Real.pi)
        have hper : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
          rw [Complex.exp_eq_one_iff]
          exact ⟨m - k, by dsimp [c]; ring⟩
        have hint' : ∫ α in (0 : ℝ)..Real.pi, Complex.exp (2 * ((m : ℂ) - (k : ℂ)) * (α : ℂ) * Complex.I) = 0 := by
          have hsc : (fun α : ℝ => Complex.exp (2 * ((m : ℂ) - (k : ℂ)) * (α : ℂ) * Complex.I)) = (fun α : ℝ => Complex.exp (2 * ((m - k : ℤ) : ℂ) * (α : ℂ) * Complex.I)) := by funext α; push_cast; rfl
          rw [hsc, hint, hper, mul_zero, Complex.exp_zero, sub_self]
        simp [hint']
    exact ⟨by simpa using heval m, fun k hk => by simp [heval k, hk]⟩
  have heval_n : ∀ n : ℕ, Ival n = ⟪eB m, v n⟫_ℂ • eB m := by
    intro n
    let evn : VSpace →L[ℂ] H0 :=
      { toFun := fun u => u n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_iff_continuousAt.mpr fun u =>
          Metric.continuousAt_iff.mpr fun ε hε =>
            ⟨ε, hε, fun u' hu' => lt_of_le_of_lt
              (by simpa [dist_eq_norm] using lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) (u' - u) n) hu'⟩ }
    apply ext_eB
    intro k
    change ⟪eB k, evn Ival⟫_ℂ = ⟪eB k, ⟪eB m, v n⟫_ℂ • eB m⟫_ℂ
    let ψ : VSpace →L[ℂ] ℂ := (innerSL ℂ (eB k)).comp evn
    have hcψ : ψ Ival = ∫ α in (0 : ℝ)..Real.pi, ψ (gFun α) :=
      (ψ.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 Real.pi)).symm
    change ψ Ival = _
    rw [hcψ]
    by_cases hkm : k = m
    · subst hkm
      rw [inner_smul_right, inner_eB, if_pos rfl, mul_one]
      exact (hcoord n).1
    · rw [inner_smul_right, inner_eB, if_neg hkm, mul_zero]
      exact (hcoord n).2 k hkm
  exact lp.ext (funext heval_n)

lemma closedGInv_step_up {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (m : ℤ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) (hv : mkSingleMode m c hc ∈ U) :
    ∃ hc' : Summable (fun n : ℕ => ‖c n * ((μSeq n : ℂ) + 2 * (m : ℂ))‖ ^ 2),
      mkSingleMode (m + 1) (fun n => c n * ((μSeq n : ℂ) + 2 * (m : ℂ))) hc' ∈ U := by
  have hH_mem : mkFinModes (stepModes {m}) (stepCoeff μSeq bH {m} (fun _ => c))
      (fun k _ => stepCoeff_summable μSeq_mem bH {m} (fun _ _ => hc) k) ∈ U :=
    closedGInv_infAction hU (X := bH)
      (by have heq : mkFinModes {m} (fun _ => c) (fun _ _ => hc) = mkSingleMode m c hc := lp.ext (funext fun n => by simp [mkFinModes_apply, mkSingleMode]); rwa [heq])
      (hasInfAction_mkFinModes {m} (fun _ => c) (fun _ _ => hc) bH)
  have hS_mem : mkFinModes (stepModes {m}) (stepCoeff μSeq bS {m} (fun _ => c))
      (fun k _ => stepCoeff_summable μSeq_mem bS {m} (fun _ _ => hc) k) ∈ U :=
    closedGInv_infAction hU (X := bS)
      (by have heq : mkFinModes {m} (fun _ => c) (fun _ _ => hc) = mkSingleMode m c hc := lp.ext (funext fun n => by simp [mkFinModes_apply, mkSingleMode]); rwa [heq])
      (hasInfAction_mkFinModes {m} (fun _ => c) (fun _ _ => hc) bS)
  have hc' : Summable (fun n : ℕ => ‖c n * ((μSeq n : ℂ) + 2 * (m : ℂ))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (hc.mul_right ((1 + 2 * ‖(m : ℂ)‖) ^ 2))
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (μSeq_mem n).1, norm_mul, Complex.norm_ofNat]
    linarith [(μSeq_mem n).2]
  refine ⟨hc', ?_⟩
  refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.add_mem hH_mem (U.smul_mem Complex.I hS_mem))
  simp only [mkSingleMode, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    mkFinModes_apply, stepCoeff_sum, Finset.sum_singleton]
  rw [smul_comm Complex.I (c n), ← smul_add, infBasis_ePlus, smul_smul]

lemma closedGInv_step_down {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (m : ℤ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) (hv : mkSingleMode m c hc ∈ U) :
    ∃ hc' : Summable (fun n : ℕ => ‖c n * ((μSeq n : ℂ) - 2 * (m : ℂ))‖ ^ 2),
      mkSingleMode (m - 1) (fun n => c n * ((μSeq n : ℂ) - 2 * (m : ℂ))) hc' ∈ U := by
  have hH_mem : mkFinModes (stepModes {m}) (stepCoeff μSeq bH {m} (fun _ => c))
      (fun k _ => stepCoeff_summable μSeq_mem bH {m} (fun _ _ => hc) k) ∈ U :=
    closedGInv_infAction hU (X := bH)
      (by have heq : mkFinModes {m} (fun _ => c) (fun _ _ => hc) = mkSingleMode m c hc := lp.ext (funext fun n => by simp [mkFinModes_apply, mkSingleMode]); rwa [heq])
      (hasInfAction_mkFinModes {m} (fun _ => c) (fun _ _ => hc) bH)
  have hS_mem : mkFinModes (stepModes {m}) (stepCoeff μSeq bS {m} (fun _ => c))
      (fun k _ => stepCoeff_summable μSeq_mem bS {m} (fun _ _ => hc) k) ∈ U :=
    closedGInv_infAction hU (X := bS)
      (by have heq : mkFinModes {m} (fun _ => c) (fun _ _ => hc) = mkSingleMode m c hc := lp.ext (funext fun n => by simp [mkFinModes_apply, mkSingleMode]); rwa [heq])
      (hasInfAction_mkFinModes {m} (fun _ => c) (fun _ _ => hc) bS)
  have hc' : Summable (fun n : ℕ => ‖c n * ((μSeq n : ℂ) - 2 * (m : ℂ))‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (hc.mul_right ((1 + 2 * ‖(m : ℂ)‖) ^ 2))
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (μSeq_mem n).1, norm_mul, Complex.norm_ofNat]
    linarith [(μSeq_mem n).2]
  refine ⟨hc', ?_⟩
  refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.sub_mem hH_mem (U.smul_mem Complex.I hS_mem))
  simp only [mkSingleMode, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
    mkFinModes_apply, stepCoeff_sum, Finset.sum_singleton]
  rw [smul_comm Complex.I (c n), ← smul_sub, infBasis_eMinus, smul_smul]

def casEig (n : ℕ) : ℝ := μSeq n * (2 - μSeq n)

lemma casEig_pos (n : ℕ) : 0 < casEig n := by
  rcases μSeq_mem n with ⟨h1, h2⟩; unfold casEig; nlinarith

lemma casEig_strictAnti : StrictAnti casEig := fun a b hab => by
  have hlt := μSeq_strictAnti hab
  have ha := μSeq_mem a; have hb := μSeq_mem b
  unfold casEig
  have hfac : casEig a - casEig b = (μSeq a - μSeq b) * (2 - μSeq a - μSeq b) := by unfold casEig; ring
  have hpos : 0 < (μSeq a - μSeq b) * (2 - μSeq a - μSeq b) := mul_pos (by linarith) (by linarith [ha.2, hb.2])
  linarith

lemma closedGInv_casimir {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (m : ℤ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) (hv : mkSingleMode m c hc ∈ U) :
    ∃ hc' : Summable (fun n : ℕ => ‖c n * (casEig n : ℂ)‖ ^ 2),
      mkSingleMode m (fun n => c n * (casEig n : ℂ)) hc' ∈ U := by
  rcases closedGInv_step_up hU m c hc hv with ⟨hc1, h1⟩
  rcases closedGInv_step_down hU (m + 1) _ hc1 h1 with ⟨hc2, h2⟩
  have hc' : Summable (fun n : ℕ => ‖c n * (casEig n : ℂ)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hc.mul_right 4)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (casEig_pos n)]
    have hle : casEig n ≤ 2 := by
      rcases μSeq_mem n with ⟨ha, hb⟩; unfold casEig; nlinarith
    exact mul_le_mul_of_nonneg_left (by nlinarith [casEig_pos n]) (sq_nonneg _)
  refine ⟨hc', ?_⟩
  let sh : ℂ := 4 * (m : ℂ) * ((m : ℂ) + 1)
  have h2' : mkSingleMode m (fun n => c n * ((μSeq n : ℂ) + 2 * (m : ℂ)) * ((μSeq n : ℂ) - 2 * ((m + 1 : ℤ) : ℂ))) hc2 ∈ U :=
    Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => by simp [mkSingleMode, add_sub_cancel_right, mul_assoc])) h2
  have hcomb := U.neg_mem (U.add_mem h2' (U.smul_mem sh hv))
  refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) hcomb
  simp only [mkSingleMode, lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.neg_apply,
    Pi.add_apply, Pi.smul_apply, ← neg_smul, ← add_smul, smul_smul, casEig, sh]
  congr 1; push_cast; ring

lemma closedGInv_isolate_basis {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (m : ℤ) (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ => ‖c n‖ ^ 2)) (hv : mkSingleMode m c hc ∈ U)
    (n₀ : ℕ) (hcn₀ : c n₀ ≠ 0) :
    (lp.single 2 n₀ (eB m) : VSpace) ∈ U := by
  have helim : ∀ (k : ℕ), k ≤ n₀ →
      ∃ (d : ℕ → ℂ) (hd : Summable (fun n : ℕ => ‖d n‖ ^ 2)),
        mkSingleMode m d hd ∈ U ∧ (∀ j < k, d j = 0) ∧ d n₀ ≠ 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨c, hc, hv, fun j hj => (Nat.not_lt_zero j hj).elim, hcn₀⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨d, hd, hdu, hzero, hdn₀⟩
      rcases closedGInv_casimir hU m d hd hdu with ⟨hd', hdu'⟩
      let d2 : ℕ → ℂ := fun n => d n * ((casEig n : ℂ) - (casEig k : ℂ))
      have hd2 : Summable (fun n : ℕ => ‖d2 n‖ ^ 2) := by
        have h1 : ∀ n, d2 n = d n * (casEig n : ℂ) - (casEig k : ℂ) * d n := fun _ => by ring
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
          ((hd'.add (hd.mul_left (‖(casEig k : ℂ)‖ ^ 2))).mul_left 2)
        have hle : ‖d2 n‖ ≤ ‖d n * (casEig n : ℂ)‖ + ‖(casEig k : ℂ)‖ * ‖d n‖ := by
          rw [h1]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        nlinarith [norm_nonneg (d2 n), sq_nonneg (‖d n * (casEig n : ℂ)‖ - ‖(casEig k : ℂ)‖ * ‖d n‖)]
      have hmem2 : mkSingleMode m d2 hd2 ∈ U := by
        refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.sub_mem hdu' (U.smul_mem (casEig k : ℂ) hdu))
        simp only [mkSingleMode, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          ← sub_smul, smul_smul, d2]
        congr 1; ring
      refine ⟨d2, hd2, hmem2, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simp [d2, hzero j hlt]
        · simp [d2]
      · refine mul_ne_zero hdn₀ (sub_ne_zero.mpr ?_)
        exact_mod_cast (casEig_strictAnti (Nat.lt_of_succ_le hk)).ne
  rcases helim n₀ le_rfl with ⟨d, hd, hdu, hzero, hdn₀⟩
  let γ₀ : ℝ := casEig n₀
  have hγ₀ : 0 < γ₀ := casEig_pos n₀
  have hpow : ∀ N : ℕ,
      ∃ hN : Summable (fun n : ℕ => ‖(d n₀)⁻¹ * d n * ((casEig n / γ₀ : ℝ) : ℂ) ^ N‖ ^ 2),
        mkSingleMode m (fun n => (d n₀)⁻¹ * d n * ((casEig n / γ₀ : ℝ) : ℂ) ^ N) hN ∈ U := by
    intro N; induction N with
    | zero =>
      refine ⟨?_, ?_⟩
      · exact (hd.mul_left (‖(d n₀)⁻¹‖ ^ 2)).congr fun n => by simp only [pow_zero, mul_one, norm_mul, mul_pow]
      · refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.smul_mem (d n₀)⁻¹ hdu); simp [mkSingleMode, smul_smul]
    | succ N ih =>
      rcases ih with ⟨hN, hNu⟩
      rcases closedGInv_casimir hU m _ hN hNu with ⟨hN', hN'u⟩
      refine ⟨?_, ?_⟩
      · refine (hN'.mul_left (‖((γ₀⁻¹ : ℝ) : ℂ)‖ ^ 2)).congr fun n => ?_
        simp only [norm_mul, mul_pow, pow_succ, div_eq_mul_inv, Complex.ofReal_mul]; ring
      · refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.smul_mem ((γ₀⁻¹ : ℝ) : ℂ) hN'u)
        simp only [mkSingleMode, lp.coeFn_smul, Pi.smul_apply, smul_smul]
        congr 1; simp only [pow_succ, div_eq_mul_inv, Complex.ofReal_mul]; ring
  let r : ℝ := casEig (n₀ + 1) / γ₀
  have hr0 : 0 ≤ r := div_nonneg (casEig_pos _).le hγ₀.le
  have hr1 : r < 1 := (div_lt_one hγ₀).mpr (casEig_strictAnti (Nat.lt_succ_self n₀))
  let seq : ℕ → VSpace := fun N => mkSingleMode m _ (hpow N).1
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 (lp.single 2 n₀ (eB m))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let D : ℝ := ‖(d n₀)⁻¹‖ * Real.sqrt (∑' n : ℕ, ‖d n‖ ^ 2)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => show ‖seq N - _‖ ≤ D * r ^ N from ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul D)
    let tgt : VSpace := lp.single 2 n₀ (eB m)
    have hsq : ‖seq N - tgt‖ ^ 2 ≤ (D * r ^ N) ^ 2 := by
      have hterm : ∀ n : ℕ, ‖(seq N - tgt) n‖ ^ 2 ≤
          (‖(d n₀)⁻¹‖ ^ 2 * (r ^ N) ^ 2) * ‖d n‖ ^ 2 := by
        intro n
        rcases lt_trichotomy n n₀ with hlt | rfl | hgt
        · have h0n : (seq N - tgt) n = 0 := by
            simp only [seq, tgt, mkSingleMode, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_of_ne hlt.ne, hzero n hlt, mul_zero, zero_mul, zero_smul, sub_zero]
          rw [h0n, norm_zero, zero_pow two_ne_zero]; positivity
        · have h0n : (seq N - tgt) n = 0 := by
            simp only [seq, tgt, mkSingleMode, lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_eq_same, inv_mul_cancel₀ hdn₀, one_mul, γ₀, div_self hγ₀.ne', Complex.ofReal_one, one_pow, one_smul, sub_self]
          rw [h0n, norm_zero, zero_pow two_ne_zero]; positivity
        · have hratio : casEig n / γ₀ ≤ r := by
            refine div_le_div_of_nonneg_right ?_ hγ₀.le
            rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt2
            · rw [← heq]
            · exact (casEig_strictAnti hlt2).le
          have hq_pos : 0 < casEig n / γ₀ := div_pos (casEig_pos n) hγ₀
          simp only [seq, tgt, mkSingleMode, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
            Pi.single_eq_of_ne hgt.ne', sub_zero, norm_smul, norm_eB m, mul_one,
            norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
          have hp : (casEig n / γ₀) ^ N ≤ r ^ N :=
            pow_le_pow_left₀ hq_pos.le hratio N
          have hp2 : ((casEig n / γ₀) ^ N) ^ 2 ≤ (r ^ N) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hq_pos.le N) hp 2
          calc (‖(d n₀)⁻¹‖ * ‖d n‖ * (casEig n / γ₀) ^ N) ^ 2
            _ = ‖(d n₀)⁻¹‖ ^ 2 * ((casEig n / γ₀) ^ N) ^ 2 * ‖d n‖ ^ 2 := by ring
            _ ≤ (‖(d n₀)⁻¹‖ ^ 2 * (r ^ N) ^ 2) * ‖d n‖ ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)) (sq_nonneg _)
      have hts := hasSum_le hterm (vspace_hasSum_norm_sq _)
        (hd.hasSum.mul_left (‖(d n₀)⁻¹‖ ^ 2 * (r ^ N) ^ 2))
      have hS2 : Real.sqrt (∑' n : ℕ, ‖d n‖ ^ 2) ^ 2 = ∑' n : ℕ, ‖d n‖ ^ 2 :=
        Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
      calc ‖seq N - lp.single 2 n₀ (eB m)‖ ^ 2
        _ ≤ (‖(d n₀)⁻¹‖ ^ 2 * (r ^ N) ^ 2) * ∑' n : ℕ, ‖d n‖ ^ 2 := hts
        _ = (D * r ^ N) ^ 2 := by dsimp [D]; rw [mul_pow, mul_pow, hS2]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (pow_nonneg hr0 N))
  exact hU.1.mem_of_tendsto htend (Eventually.of_forall fun N => (hpow N).2)

lemma mu_add_even_ne_zero (n : ℕ) (m : ℤ) : (μSeq n : ℂ) + 2 * (m : ℂ) ≠ 0 := by
  intro h
  have hr : μSeq n + 2 * (m : ℝ) = 0 := by exact_mod_cast h
  rcases μSeq_mem n with ⟨h1, h2⟩
  have hm1 : (-1 : ℤ) < m := by
    have : (-1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hm2 : m < (1 : ℤ) := by
    have : (m : ℝ) < 1 := by linarith
    exact_mod_cast this
  have hm0 : m = 0 := by omega
  subst hm0; simp at hr; linarith

lemma mu_sub_even_ne_zero (n : ℕ) (m : ℤ) : (μSeq n : ℂ) - 2 * (m : ℂ) ≠ 0 := by
  simpa [sub_eq_add_neg, mul_neg] using mu_add_even_ne_zero n (-m)

lemma closedGInv_full_summand {U : Submodule ℂ VSpace}
    (hU : OMA.S_mo_199129.IsClosedGInvariant SL2R U) (n₀ : ℕ) (m₀ : ℤ)
    (hm₀ : (lp.single 2 n₀ (eB m₀) : VSpace) ∈ U) (u : H0) :
    (lp.single 2 n₀ u : VSpace) ∈ U := by
  have hsingle_as_mode : ∀ k : ℤ,
      ∃ hk : Summable (fun n : ℕ => ‖if n = n₀ then (1 : ℂ) else 0‖ ^ 2),
        (lp.single 2 n₀ (eB k) : VSpace) =
          mkSingleMode k (fun n => if n = n₀ then 1 else 0) hk := by
    intro k
    refine ⟨summable_of_ne_finset_zero (s := {n₀}) (fun n hn => by have hne : n ≠ n₀ := fun h => hn (Finset.mem_singleton.mpr h); simp [hne]), ?_⟩
    ext n; by_cases h : n = n₀ <;> simp [mkSingleMode, lp.single_apply, h]
  have hup : ∀ (k : ℤ), (lp.single 2 n₀ (eB k) : VSpace) ∈ U →
      (lp.single 2 n₀ (eB (k + 1)) : VSpace) ∈ U := by
    intro k hk
    rcases hsingle_as_mode k with ⟨hs, heq⟩
    rw [heq] at hk
    rcases closedGInv_step_up hU k _ hs hk with ⟨hs', hmem⟩
    have hne := mu_add_even_ne_zero n₀ k
    refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.smul_mem ((μSeq n₀ : ℂ) + 2 * (k : ℂ))⁻¹ hmem)
    by_cases h : n = n₀ <;> simp [mkSingleMode, lp.single_apply, h, smul_smul, inv_mul_cancel₀ hne]
  have hdn : ∀ (k : ℤ), (lp.single 2 n₀ (eB k) : VSpace) ∈ U →
      (lp.single 2 n₀ (eB (k - 1)) : VSpace) ∈ U := by
    intro k hk
    rcases hsingle_as_mode k with ⟨hs, heq⟩
    rw [heq] at hk
    rcases closedGInv_step_down hU k _ hs hk with ⟨hs', hmem⟩
    have hne := mu_sub_even_ne_zero n₀ k
    refine Eq.subst (motive := (· ∈ U)) (lp.ext (funext fun n => Eq.symm ?_)) (U.smul_mem ((μSeq n₀ : ℂ) - 2 * (k : ℂ))⁻¹ hmem)
    by_cases h : n = n₀ <;> simp [mkSingleMode, lp.single_apply, h, smul_smul, inv_mul_cancel₀ hne]
  have hall : ∀ m : ℤ, (lp.single 2 n₀ (eB m) : VSpace) ∈ U := by
    intro m
    by_cases hle : m₀ ≤ m
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = m₀ + d := ⟨(m - m₀).toNat, by omega⟩
      rw [hd]; clear hle hd
      induction d with
      | zero => simpa using hm₀
      | succ d ih =>
        rw [show m₀ + ((d + 1 : ℕ) : ℤ) = (m₀ + d) + 1 by push_cast; ring]
        exact hup _ ih
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, m = m₀ - d := ⟨(m₀ - m).toNat, by omega⟩
      rw [hd]; clear hle hd
      induction d with
      | zero => simpa using hm₀
      | succ d ih =>
        rw [show m₀ - ((d + 1 : ℕ) : ℤ) = (m₀ - d) - 1 by push_cast; ring]
        exact hdn _ ih
  let S : Submodule ℂ H0 :=
    { carrier := {x : H0 | (lp.single 2 n₀ x : VSpace) ∈ U}
      zero_mem' := by simpa using U.zero_mem
      add_mem' := fun {a b} ha hb => by simpa [lp.single_add] using U.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        have : (lp.single 2 n₀ (c • a) : VSpace) = c • lp.single 2 n₀ a := by
          ext n; by_cases h : n = n₀ <;> simp [lp.single_apply, h]
        change (lp.single 2 n₀ (c • a) : VSpace) ∈ U
        rw [this]; exact U.smul_mem c ha }
  have hS_closed : IsClosed (S : Set H0) :=
    hU.1.preimage (lp.isometry_single (E := fun _ : ℕ => H0) (p := 2) n₀).continuous
  have hspan : (Submodule.span ℂ (Set.range eB)).topologicalClosure ≤ S :=
    closure_minimal (Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hall m)) hS_closed
  have htop : (Submodule.span ℂ (Set.range eB)).topologicalClosure = ⊤ := by
    have heq : Set.range eB = Set.range (@fourierLp Real.pi instFactPiPos 2 _) := by
      ext x; simp [eB, coe_fourierBasis]
    rw [heq]; exact span_fourierLp_closure_eq_top (p := 2) (by simp)
  exact hspan (htop.symm ▸ trivial)

lemma subquotient_summand {U₁ U₂ : Submodule ℂ VSpace}
    (h₁ : OMA.S_mo_199129.IsClosedGInvariant SL2R U₁)
    (h₂ : OMA.S_mo_199129.IsClosedGInvariant SL2R U₂)
    (hle : U₁ ≤ U₂) (hne : U₁ ≠ U₂) :
    ∃ n₀ : ℕ, (∀ u : H0, (lp.single 2 n₀ u : VSpace) ∈ U₂) ∧
      (∀ v ∈ U₁, v n₀ = 0) := by
  have hex : ∃ v ∈ U₂, v ∉ U₁ := by
    by_contra h; push Not at h
    exact hne (le_antisymm hle h)
  rcases hex with ⟨v, hv₂, hv₁⟩
  have hex_m : ∃ m : ℤ, ∃ hm : Summable (fun n : ℕ => ‖⟪eB m, v n⟫_ℂ‖ ^ 2),
      mkSingleMode m (fun n => ⟪eB m, v n⟫_ℂ) hm ∉ U₁ := by
    by_contra hall; push Not at hall
    have hmem : v ∈ U₁ := by
      haveI : CompleteSpace U₁ := h₁.1.completeSpace_coe
      rw [← U₁.orthogonal_orthogonal]
      intro w hw
      have hhm : ∀ m : ℤ, Summable (fun n : ℕ => ‖⟪eB m, v n⟫_ℂ‖ ^ 2) := fun m =>
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
          have h1 := norm_inner_le_norm (𝕜 := ℂ) (eB m) (v n)
          rw [norm_eB m, one_mul] at h1
          exact sq_le_sq' (by linarith [norm_nonneg ⟪eB m, v n⟫_ℂ]) h1)
          ((memℓp_two_iff _).mp v.2)
      have hwm : ∀ m : ℤ, (∑' n : ℕ, starRingEnd ℂ ⟪eB m, v n⟫_ℂ * ⟪eB m, w n⟫_ℂ) = 0 := by
        intro m
        have h0 : ⟪mkSingleMode m (fun n => ⟪eB m, v n⟫_ℂ) (hhm m), w⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal U₁ w).mp hw _ (hall m (hhm m))
        rw [lp.inner_eq_tsum] at h0
        simpa only [mkSingleMode, inner_smul_left] using h0
      have hpar : ∀ u : VSpace, Summable (fun p : ℕ × ℤ => ‖⟪eB p.2, u p.1⟫_ℂ‖ ^ 2) := by
        intro u
        have hrow : ∀ n : ℕ, HasSum (fun m : ℤ => ‖⟪eB m, u n⟫_ℂ‖ ^ 2) (‖u n‖ ^ 2) := fun n => by
          have hr := lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num)
            ((@fourierBasis Real.pi instFactPiPos).repr (u n))
          rw [LinearIsometryEquiv.norm_map] at hr
          have ht2 : (2 : ENNReal).toReal = 2 := by norm_num
          rw [ht2] at hr
          refine (by simpa only [Real.rpow_two] using hr : HasSum _ (‖u n‖ ^ 2)).congr_fun fun m => ?_
          symm; change ‖((@fourierBasis Real.pi instFactPiPos).repr (u n)) m‖ ^ 2 = ‖⟪eB m, u n⟫_ℂ‖ ^ 2
          rw [(@fourierBasis Real.pi instFactPiPos).repr_apply_apply]; rfl
        rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
        exact ⟨fun n => (hrow n).summable, by
          simpa only [fun n => (hrow n).tsum_eq] using (memℓp_two_iff _).mp u.2⟩
      have hpair : Summable (fun p : ℕ × ℤ =>
          starRingEnd ℂ ⟪eB p.2, v p.1⟫_ℂ * ⟪eB p.2, w p.1⟫_ℂ) :=
        Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => by
            rw [norm_mul, RCLike.norm_conj]
            nlinarith [sq_nonneg (‖⟪eB p.2, v p.1⟫_ℂ‖ - ‖⟪eB p.2, w p.1⟫_ℂ‖)])
          (((hpar v).add (hpar w)).div_const 2)
      have hrow_in : ∀ n : ℕ,
          (∑' m : ℤ, starRingEnd ℂ ⟪eB m, v n⟫_ℂ * ⟪eB m, w n⟫_ℂ) = ⟪v n, w n⟫_ℂ := fun n => by
        have ht0 := (innerSL ℂ (w n)).hasSum ((@fourierBasis Real.pi instFactPiPos).hasSum_repr (v n))
        have ht : HasSum (fun m : ℤ => ⟪w n, ⟪eB m, v n⟫_ℂ • eB m⟫_ℂ) ⟪w n, v n⟫_ℂ :=
          ht0.congr_fun fun m => by
            change ⟪w n, ⟪eB m, v n⟫_ℂ • eB m⟫_ℂ = ⟪w n, ((@fourierBasis Real.pi instFactPiPos).repr (v n)) m • (@fourierBasis Real.pi instFactPiPos) m⟫_ℂ
            rw [(@fourierBasis Real.pi instFactPiPos).repr_apply_apply]; rfl
        have hconj : HasSum (fun m : ℤ => starRingEnd ℂ ⟪eB m, v n⟫_ℂ * ⟪eB m, w n⟫_ℂ)
            ⟪v n, w n⟫_ℂ := by
          have hc := (Complex.conjCLE.toContinuousLinearMap).hasSum ht
          change HasSum (fun m : ℤ => starRingEnd ℂ ⟪w n, ⟪eB m, v n⟫_ℂ • eB m⟫_ℂ)
            (starRingEnd ℂ ⟪w n, v n⟫_ℂ) at hc
          rw [inner_conj_symm] at hc
          refine hc.congr_fun fun m => ?_
          rw [inner_smul_right, map_mul, inner_conj_symm, inner_conj_symm]
        exact hconj.tsum_eq
      have hvw : ⟪v, w⟫_ℂ = 0 := by
        rw [lp.inner_eq_tsum]
        simp_rw [← hrow_in]
        let G : ℕ → ℤ → ℂ := fun n m => starRingEnd ℂ ⟪eB m, v n⟫_ℂ * ⟪eB m, w n⟫_ℂ
        have hGr : ∀ n : ℕ, Summable (G n) := fun n =>
          Summable.comp_injective hpair (i := fun m : ℤ => (n, m)) (fun _ _ h => (Prod.mk.inj h).2)
        have hGc : ∀ m : ℤ, Summable (fun n : ℕ => G n m) := fun m =>
          Summable.comp_injective hpair (i := fun n : ℕ => (n, m)) (fun _ _ h => (Prod.mk.inj h).1)
        have hcomm : (∑' m : ℤ, ∑' n : ℕ, G n m) = ∑' n : ℕ, ∑' m : ℤ, G n m :=
          Summable.tsum_comm' (f := G) hpair hGr hGc
        have hzero_m : (∑' m : ℤ, ∑' n : ℕ, G n m) = 0 :=
          by simp only [G, hwm, tsum_zero]
        exact hcomm.symm.trans hzero_m
      exact inner_eq_zero_symm.mp hvw
    exact hv₁ hmem
  rcases hex_m with ⟨m₀, hm₀, hnot₁⟩
  let pm : VSpace := mkSingleMode m₀ (fun n => ⟪eB m₀, v n⟫_ℂ) hm₀
  have hpm₂ : pm ∈ U₂ := closedGInv_projK h₂ v hv₂ m₀
  have hex_n : ∃ n : ℕ, ⟪eB m₀, v n⟫_ℂ ≠ 0 ∧ (lp.single 2 n (eB m₀) : VSpace) ∉ U₁ := by
    by_contra hall; push Not at hall
    have hmem : pm ∈ U₁ := by
      have hs := lp.hasSum_single (p := (2 : ENNReal)) (by simp) pm
      refine h₁.1.mem_of_tendsto hs (Eventually.of_forall fun F => U₁.sum_mem fun n _ => ?_)
      change lp.single 2 n (⟪eB m₀, v n⟫_ℂ • eB m₀) ∈ U₁
      by_cases hc : ⟪eB m₀, v n⟫_ℂ = 0
      · simp [hc]
      · have hsm : (lp.single 2 n (⟪eB m₀, v n⟫_ℂ • eB m₀) : VSpace) =
            ⟪eB m₀, v n⟫_ℂ • lp.single 2 n (eB m₀) := by
          ext k; by_cases hk : k = n <;> simp [lp.single_apply, hk]
        rw [hsm]; exact U₁.smul_mem _ (hall n hc)
    exact hnot₁ hmem
  rcases hex_n with ⟨n₀, hcn₀, hnot_n₀⟩
  have hfull₂ : ∀ u : H0, (lp.single 2 n₀ u : VSpace) ∈ U₂ :=
    closedGInv_full_summand h₂ n₀ m₀ (closedGInv_isolate_basis h₂ m₀ _ hm₀ hpm₂ n₀ hcn₀)
  refine ⟨n₀, hfull₂, fun y hy => ?_⟩
  by_contra hyn₀
  have hex_k : ∃ k : ℤ, ⟪eB k, y n₀⟫_ℂ ≠ 0 := by
    by_contra hk; push Not at hk
    apply hyn₀
    apply ext_eB
    intro k; simpa [eB] using hk k
  rcases hex_k with ⟨k, hky⟩
  have hpy := closedGInv_projK h₁ y hy k
  have hbk := closedGInv_isolate_basis h₁ k _ _ hpy n₀ hky
  exact hnot_n₀ (closedGInv_full_summand h₁ n₀ k hbk (eB m₀))

/-! #### `H¹(g, k; W) = 0` for every irreducible closed subquotient `W` of `V` -/

lemma h1_vanishes_summand (n₀ : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] [T2Space W] [DistribMulAction SL2R W]
    (Φ : H0 →ₗ[ℂ] W) (hΦ_homeo : IsHomeomorph Φ)
    (hΦ_eq : ∀ (g : SL2R) (u : H0), Φ (actL2 (μSeq n₀) g u) = g • Φ u) :
    OMA.S_mo_199129.H1RelativeVanishes W slExp so2 := by
  let e : H0 ≃ₜ W := hΦ_homeo.homeomorph Φ
  have he_apply : ∀ u : H0, e u = Φ u := fun _ => rfl
  let Φeq : H0 ≃ₗ[ℂ] W := LinearEquiv.ofBijective Φ hΦ_homeo.bijective
  have hsymm_apply : ∀ w : W, e.symm w = Φeq.symm w := fun w =>
    hΦ_homeo.bijective.1 (by change e (e.symm w) = Φeq (Φeq.symm w); rw [e.apply_symm_apply, Φeq.apply_symm_apply])
  have hsymm_lin : ∀ a b : W, e.symm (a + b) = e.symm a + e.symm b := fun a b => by
    simp [hsymm_apply]
  have hsymm_sub : ∀ a b : W, e.symm (a - b) = e.symm a - e.symm b := fun a b => by
    simp [hsymm_apply]
  have hsymm_smul : ∀ (c : ℂ) (a : W), e.symm (c • a) = c • e.symm a := fun c a => by
    simp [hsymm_apply]
  have hsymm_g : ∀ (g : SL2R) (w : W), e.symm (g • w) = actL2 (μSeq n₀) g (e.symm w) :=
    fun g w => hΦ_homeo.bijective.1 (by
      change e (e.symm (g • w)) = Φ (actL2 (μSeq n₀) g (e.symm w))
      rw [e.apply_symm_apply, hΦ_eq, ← he_apply, e.apply_symm_apply])
  have hsingle_smul : ∀ (g : SL2R) (u : H0),
      g • (lp.single 2 n₀ u : VSpace) = lp.single 2 n₀ (actL2 (μSeq n₀) g u) := by
    intro g u; ext n; by_cases h : n = n₀ <;> simp [vspace_smul_apply, lp.single_apply, h]
  have hact_W : ∀ (X : sl2) (w u : W),
      OMA.S_mo_199129.HasInfAction slExp X w u ↔
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • X)) (e.symm w) - e.symm w))
        (𝓝[≠] 0) (𝓝 (e.symm u)) := by
    intro X w u; constructor
    · intro h
      refine ((e.symm.continuous.tendsto u).comp h).congr fun t => ?_
      simp [Function.comp, hsymm_smul, hsymm_sub, hsymm_g]
    · intro h
      have h1 := (e.continuous.tendsto (e.symm u)).comp h
      rw [e.apply_symm_apply] at h1
      refine h1.congr fun t => ?_
      simp only [Function.comp_apply, he_apply, map_smul, map_sub, hΦ_eq]
      simp only [← he_apply, e.apply_symm_apply]
  have hbasis_act : ∀ (X : sl2) (m : ℤ),
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • X)) (eB m) - eB m))
        (𝓝[≠] 0) (𝓝 (infBasis (μSeq n₀) X m)) := by
    intro X m
    rcases uniform_deriv_eB m X with ⟨δ, hδ, C, hC, hub⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min δ (ε / (C + 1)), lt_min hδ (by positivity), fun t ht0 htd => ?_⟩
    have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
    rw [Real.dist_eq, sub_zero] at htd
    rw [dist_eq_norm]
    calc ‖((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • X)) (eB m) - eB m) -
            infBasis (μSeq n₀) X m‖
      _ ≤ C * |t| := hub _ (μSeq_mem n₀) t htne (lt_of_lt_of_le htd (min_le_left _ _)).le
      _ ≤ (C + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le htd (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hJ_inner : ∀ (u du : H0) (m : ℤ),
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) u - u))
        (𝓝[≠] 0) (𝓝 du) →
      ⟪eB m, du⟫_ℂ = (-2 * (m : ℂ) * Complex.I) * ⟪eB m, u⟫_ℂ := by
    intro u du m ht
    have h1 : Filter.Tendsto
        (fun t : ℝ => ⟪eB m, ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) u - u)⟫_ℂ)
        (𝓝[≠] 0) (𝓝 ⟪eB m, du⟫_ℂ) := ((innerSL ℂ (eB m)).continuous.tendsto du).comp ht
    have hform : ∀ t : ℝ, t ≠ 0 →
        ⟪eB m, ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) u - u)⟫_ℂ =
          (((t⁻¹ : ℝ) : ℂ) * (Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) - 1)) *
            ⟪eB m, u⟫_ℂ := by
      intro t _
      rw [slExp_smul_bJ, inner_smul_right, inner_sub_right]
      let T : H0 →ₗᵢ[ℂ] H0 :=
        { (actL2 (μSeq n₀) (rotSL t)).toLinearMap with
          norm_map' := actL2_rotSL_norm (μSeq_mem n₀) t }
      have hTe : T (actL2 (μSeq n₀) (rotSL (-t)) (eB m)) = eB m := by
        change actL2 (μSeq n₀) (rotSL t) (actL2 (μSeq n₀) (rotSL (-t)) (eB m)) = eB m
        rw [← actL2_mul (μSeq_mem n₀), ← rotSL_add, add_neg_cancel]
        have h0 : rotSL 0 = 1 := by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
        rw [h0, actL2_one (μSeq_mem n₀)]
      have hadj : ⟪eB m, actL2 (μSeq n₀) (rotSL t) u⟫_ℂ =
          Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) * ⟪eB m, u⟫_ℂ := by
        calc ⟪eB m, actL2 (μSeq n₀) (rotSL t) u⟫_ℂ
          _ = ⟪T (actL2 (μSeq n₀) (rotSL (-t)) (eB m)), T u⟫_ℂ := by rw [hTe]; rfl
          _ = ⟪actL2 (μSeq n₀) (rotSL (-t)) (eB m), u⟫_ℂ := T.inner_map_map _ _
          _ = Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) * ⟪eB m, u⟫_ℂ := by
              rw [actL2_rotSL_eB (μSeq_mem n₀), inner_smul_left, ← Complex.exp_conj]
              congr 2; simp only [map_neg, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg, Complex.ofReal_neg]; ring
      rw [hadj]; ring
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)))
        (-2 * (m : ℂ) * Complex.I) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
        (-(2 * (m : ℂ) * Complex.I))).cexp)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only [id]; congr 1; ring)).congr_deriv
        (by simp)
    have h2 : Filter.Tendsto
        (fun t : ℝ => (((t⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) - 1)) * ⟪eB m, u⟫_ℂ)
        (𝓝[≠] 0) (𝓝 ((-2 * (m : ℂ) * Complex.I) * ⟪eB m, u⟫_ℂ)) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mul_const ⟪eB m, u⟫_ℂ
      refine this.congr fun t => ?_
      simp [smul_eq_mul]
    exact tendsto_nhds_unique h1
      (h2.congr' (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun t ht => (hform t ht).symm)))
  have hsmooth_get : ∀ w : W, OMA.S_mo_199129.IsSmoothVector slExp w →
      ∀ X : sl2, ∃ dw : W, OMA.S_mo_199129.HasInfAction slExp X w dw := by
    rintro w ⟨D, h0, _, hd⟩ X
    refine ⟨D [X] 1, ?_⟩
    have h1 := hd X [] 1
    simp only [h0, one_mul] at h1
    exact h1.congr fun t => by simp only [one_smul]
  intro f ⟨hf_add, hf_smul, hf_sm, hf_k, hf_coc⟩
  have hfJ : f bJ = 0 := hf_k bJ (by rw [mem_so2_iff_bJ]; exact ⟨1, by simp⟩)
  let uH : H0 := e.symm (f bH)
  let uS : H0 := e.symm (f bS)
  have hact_zero : ∀ X : sl2, OMA.S_mo_199129.HasInfAction slExp X (0 : W) 0 := by
    intro X; simp [OMA.S_mo_199129.HasInfAction, tendsto_const_nhds]
  have hJH : Filter.Tendsto
      (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) uH - uH))
      (𝓝[≠] 0) (𝓝 ((2 : ℂ) • uS)) := by
    rcases hsmooth_get (f bH) (hf_sm bH) bJ with ⟨dw, hdw⟩
    have hc := hf_coc bJ bH dw 0 hdw (by rw [hfJ]; exact hact_zero bH)
    rw [bracket_JH, hf_smul, sub_zero, sub_eq_zero] at hc
    rw [hc] at hdw
    simpa [hsymm_smul, uH, uS] using (hact_W bJ (f bH) ((2 : ℂ) • f bS)).mp hdw
  have hJS : Filter.Tendsto
      (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) uS - uS))
      (𝓝[≠] 0) (𝓝 ((-2 : ℂ) • uH)) := by
    rcases hsmooth_get (f bS) (hf_sm bS) bJ with ⟨dw, hdw⟩
    have hc := hf_coc bJ bS dw 0 hdw (by rw [hfJ]; exact hact_zero bS)
    rw [bracket_JS, hf_smul, sub_zero, sub_eq_zero] at hc
    rw [hc] at hdw
    have h2 := (hact_W bJ (f bS) (((-2 : ℝ) : ℂ) • f bH)).mp hdw
    rw [hsymm_smul] at h2
    have h2c : (((-2 : ℝ) : ℂ)) • uH = (-2 : ℂ) • uH := by push_cast; rfl
    change Filter.Tendsto _ _ (𝓝 ((((-2 : ℝ) : ℂ)) • uH)) at h2
    rwa [h2c] at h2
  let cP : H0 := uH + Complex.I • uS
  let cM : H0 := uH - Complex.I • uS
  have hcP_eq : cP = ⟪eB 1, cP⟫_ℂ • eB 1 := by
    have hd : Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) cP - cP))
        (𝓝[≠] 0) (𝓝 ((-2 * Complex.I) • cP)) := by
      have h := hJH.add (hJS.const_smul Complex.I)
      have ht : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) cP - cP))
          (𝓝[≠] 0) (𝓝 ((2 : ℂ) • uS + Complex.I • ((-2 : ℂ) • uH))) :=
        h.congr fun t => by simp only [Pi.add_apply, Pi.smul_apply, cP, map_add, map_smul, smul_add, smul_sub, smul_comm Complex.I ((t⁻¹ : ℝ) : ℂ)]; abel
      convert ht using 2
      simp only [cP, smul_add, smul_smul]
      rw [show (-2 * Complex.I) * Complex.I = (2 : ℂ) by
        linear_combination (-2 : ℂ) * Complex.I_sq]
      rw [show Complex.I * (-2 : ℂ) = -2 * Complex.I by ring]; abel
    apply ext_eB
    intro m
    by_cases hm : m = 1
    · subst hm
      rw [inner_smul_right, inner_eB, if_pos rfl, mul_one]
    · have hi := hJ_inner cP ((-2 * Complex.I) • cP) m hd
      rw [inner_smul_right] at hi
      have h0 : ⟪eB m, cP⟫_ℂ = 0 := by
        have hsub : (2 * ((m : ℂ) - 1) * Complex.I) * ⟪eB m, cP⟫_ℂ = 0 := by
          linear_combination hi
        refine (mul_eq_zero.mp hsub).resolve_left
          (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        exact sub_ne_zero.mpr (by exact_mod_cast hm)
      rw [h0, inner_smul_right, (by rw [inner_eB, if_neg hm] : ⟪eB m, _⟫_ℂ = 0),
        mul_zero]
  have hcM_eq : cM = ⟪eB (-1), cM⟫_ℂ • eB (-1) := by
    have hd : Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) cM - cM))
        (𝓝[≠] 0) (𝓝 ((2 * Complex.I) • cM)) := by
      have h := hJH.sub (hJS.const_smul Complex.I)
      have ht : Filter.Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n₀) (slExp (t • bJ)) cM - cM))
          (𝓝[≠] 0) (𝓝 ((2 : ℂ) • uS - Complex.I • ((-2 : ℂ) • uH))) :=
        h.congr fun t => by simp only [Pi.sub_apply, Pi.smul_apply, cM, map_sub, map_smul, smul_sub, smul_comm Complex.I ((t⁻¹ : ℝ) : ℂ)]; abel
      convert ht using 2
      simp only [cM, smul_sub, smul_smul]
      rw [show (2 * Complex.I) * Complex.I = (-2 : ℂ) by
        linear_combination (2 : ℂ) * Complex.I_sq]
      rw [show Complex.I * (-2 : ℂ) = -(2 * Complex.I) by ring, neg_smul, neg_smul,
        sub_neg_eq_add, sub_neg_eq_add, add_comm]
    apply ext_eB
    intro m
    by_cases hm : m = -1
    · subst hm
      rw [inner_smul_right, inner_eB, if_pos rfl, mul_one]
    · have hi := hJ_inner cM ((2 * Complex.I) • cM) m hd
      rw [inner_smul_right] at hi
      have h0 : ⟪eB m, cM⟫_ℂ = 0 := by
        have hsub : (2 * ((m : ℂ) + 1) * Complex.I) * ⟪eB m, cM⟫_ℂ = 0 := by
          linear_combination hi
        refine (mul_eq_zero.mp hsub).resolve_left
          (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        intro heq
        apply hm; exact_mod_cast (eq_neg_of_add_eq_zero_left heq)
      rw [h0, inner_smul_right, (by rw [inner_eB, if_neg hm] : ⟪eB m, _⟫_ℂ = 0),
        mul_zero]
  set aP : ℂ := ⟪eB 1, cP⟫_ℂ
  set aM : ℂ := ⟪eB (-1), cM⟫_ℂ
  have huH : uH = ((2 : ℂ)⁻¹ * aP) • eB 1 + ((2 : ℂ)⁻¹ * aM) • eB (-1) := by
    have : uH = (2 : ℂ)⁻¹ • (cP + cM) := by
      simp only [cP, cM]; module
    rw [this, hcP_eq, hcM_eq, smul_add, smul_smul, smul_smul]
  have huS : uS = (-(2 : ℂ)⁻¹ * Complex.I * aP) • eB 1 +
      ((2 : ℂ)⁻¹ * Complex.I * aM) • eB (-1) := by
    have : uS = (-(2 : ℂ)⁻¹ * Complex.I) • (cP - cM) := by
      simp only [cP, cM, smul_sub, smul_add, smul_smul]
      have h1 : -(2 : ℂ)⁻¹ * Complex.I * Complex.I = (2 : ℂ)⁻¹ := by
        calc _ = -(2 : ℂ)⁻¹ * Complex.I ^ 2 := by ring
          _ = (2 : ℂ)⁻¹ := by rw [Complex.I_sq]; ring
      rw [h1]; module
    rw [this, hcP_eq, hcM_eq, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  have hlin_act : ∀ (X : sl2) (α β : ℂ),
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) •
          (actL2 (μSeq n₀) (slExp (t • X)) (α • eB 1 + β • eB (-1)) - (α • eB 1 + β • eB (-1))))
        (𝓝[≠] 0) (𝓝 (α • infBasis (μSeq n₀) X 1 + β • infBasis (μSeq n₀) X (-1))) := by
    intro X α β
    refine (((hbasis_act X 1).const_smul α).add ((hbasis_act X (-1)).const_smul β)).congr fun t => ?_
    simp only [Pi.add_apply, map_add, map_smul, smul_add, smul_sub, smul_comm ((t⁻¹ : ℝ) : ℂ) α, smul_comm ((t⁻¹ : ℝ) : ℂ) β]; abel
  have hHS_eq :
      (-(2 : ℂ)⁻¹ * Complex.I * aP) • infBasis (μSeq n₀) bH 1 +
      ((2 : ℂ)⁻¹ * Complex.I * aM) • infBasis (μSeq n₀) bH (-1) -
      (((2 : ℂ)⁻¹ * aP) • infBasis (μSeq n₀) bS 1 +
       ((2 : ℂ)⁻¹ * aM) • infBasis (μSeq n₀) bS (-1)) = 0 := by
    have hd1 : OMA.S_mo_199129.HasInfAction slExp bH (f bS)
        (e ((-(2 : ℂ)⁻¹ * Complex.I * aP) • infBasis (μSeq n₀) bH 1 +
            ((2 : ℂ)⁻¹ * Complex.I * aM) • infBasis (μSeq n₀) bH (-1))) := by
      rw [hact_W, e.symm_apply_apply]
      have htmp := hlin_act bH (-(2 : ℂ)⁻¹ * Complex.I * aP) ((2 : ℂ)⁻¹ * Complex.I * aM)
      rwa [← huS] at htmp
    have hd2 : OMA.S_mo_199129.HasInfAction slExp bS (f bH)
        (e (((2 : ℂ)⁻¹ * aP) • infBasis (μSeq n₀) bS 1 +
            ((2 : ℂ)⁻¹ * aM) • infBasis (μSeq n₀) bS (-1))) := by
      rw [hact_W, e.symm_apply_apply]
      have htmp := hlin_act bS ((2 : ℂ)⁻¹ * aP) ((2 : ℂ)⁻¹ * aM)
      rwa [← huH] at htmp
    have hc := hf_coc bH bS _ _ hd1 hd2
    rw [bracket_HS, hf_smul, hfJ, smul_zero, sub_zero] at hc
    have := congrArg e.symm hc
    simpa [hsymm_sub, e.symm_apply_apply, show e.symm 0 = 0 by simp [hsymm_apply]] using this
  have ha_eq : aP = aM := by
    have h0 := congrArg (fun x : H0 => ⟪eB 0, x⟫_ℂ) hHS_eq
    have horth : ∀ k : ℤ, ⟪eB 0, eB k⟫_ℂ = if 0 = k then 1 else 0 := inner_eB 0
    simp only [infBasis_bH, infBasis_bS, inner_sub_right, inner_add_right, inner_smul_right,
      horth, inner_zero_right] at h0
    norm_num at h0
    have hfac : (-Complex.I * (((μSeq n₀ : ℂ) - 2) / 2)) * (aP - aM) = 0 := by
      linear_combination h0
    have hne : -Complex.I * (((μSeq n₀ : ℂ) - 2) / 2) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero ?_ two_ne_zero)
      exact mu_sub_even_ne_zero n₀ 1 |> fun h => by simpa using h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  let c0 : ℂ := aP / (μSeq n₀ : ℂ)
  have hμ_ne : (μSeq n₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (μSeq_mem n₀).1.ne'
  let v0 : W := e (c0 • eB 0)
  have hv0_smooth : OMA.S_mo_199129.IsSmoothVector slExp v0 := by
    have hV : OMA.S_mo_199129.IsSmoothVector slExp (lp.single 2 n₀ (c0 • eB 0) : VSpace) := by
      have hc : Summable (fun n : ℕ => ‖if n = n₀ then c0 else 0‖ ^ 2) :=
        summable_of_ne_finset_zero (s := {n₀}) (fun n hn => by have hne : n ≠ n₀ := fun h => hn (Finset.mem_singleton.mpr h); simp [hne])
      refine Eq.subst (motive := OMA.S_mo_199129.IsSmoothVector slExp) (lp.ext (funext fun n => Eq.symm ?_)) (isSmoothVector_singleMode 0 _ hc); by_cases h : n = n₀ <;> simp [mkSingleMode, lp.single_apply, h]
    rcases hV with ⟨D, hD0, hDc, hDd⟩
    let pr : VSpace →L[ℂ] H0 :=
      { toFun := fun u => u n₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_iff_continuousAt.mpr fun u =>
          Metric.continuousAt_iff.mpr fun ε hε =>
            ⟨ε, hε, fun u' hu' => lt_of_le_of_lt
              (by simpa [dist_eq_norm] using lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) (u' - u) n₀) hu'⟩ }
    refine ⟨fun w g => e (pr (D w g)), fun g => ?_, fun w => e.continuous.comp (pr.continuous.comp (hDc w)),
      fun X w g => ?_⟩
    · dsimp only; rw [hD0, he_apply]
      change Φ ((g • (lp.single 2 n₀ (c0 • eB 0) : VSpace)) n₀) = g • Φ (c0 • eB 0)
      rw [vspace_smul_apply, lp.single_apply_self, hΦ_eq]
    · have h1 := (e.continuous.comp pr.continuous).tendsto (D (X :: w) g) |>.comp (hDd X w g)
      refine h1.congr fun t => ?_
      simp [Function.comp, he_apply, map_smul, map_sub]
  refine ⟨v0, hv0_smooth, ?_, ?_⟩
  · intro Z hZ
    rcases (mem_so2_iff_bJ Z).mp hZ with ⟨r, rfl⟩
    rw [hact_W, e.symm_apply_apply, show e.symm 0 = 0 by simp [hsymm_apply]]
    have := (hbasis_act (r • bJ) 0).const_smul c0
    have hinf : c0 • infBasis (μSeq n₀) (r • bJ) 0 = 0 := by simp [infBasis, bJ]
    rw [hinf] at this
    exact this.congr fun t => by simp [map_smul, smul_sub, smul_comm c0]
  · intro X
    rw [hact_W, e.symm_apply_apply]
    have h := (hbasis_act X 0).const_smul c0
    suffices htarget : c0 • infBasis (μSeq n₀) X 0 = e.symm (f X) by
      rw [← htarget]
      exact h.congr fun t => by simp [map_smul, smul_sub, smul_comm c0]
    conv_rhs => rw [sl2_decomp X]
    simp only [hf_add, hf_smul, hfJ, smul_zero, zero_add, hsymm_lin, hsymm_smul]
    change _ = (((X.1 0 0 : ℝ) : ℂ) • uH + (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) • uS)
    rw [huH, huS, ← ha_eq]
    simp only [infBasis, Int.cast_zero, mul_zero, zero_mul, zero_smul, zero_add, add_zero,
      sub_zero, smul_add, smul_smul, c0]
    have hc1 : aP / (μSeq n₀ : ℂ) *
        ((((X.1 0 0 : ℝ) : ℂ) - Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
          ((μSeq n₀ : ℂ) / 2)) =
        ((X.1 0 0 : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * aP) +
        (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I * aP) := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero; field_simp [hμ_ne, h2]; ring
    have hc2 : aP / (μSeq n₀ : ℂ) *
        ((((X.1 0 0 : ℝ) : ℂ) + Complex.I * (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)) *
          ((μSeq n₀ : ℂ) / 2)) =
        ((X.1 0 0 : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * aP) +
        (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * Complex.I * aP) := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero; field_simp [hμ_ne, h2]
    rw [hc1, hc2]
    apply ext_eB; intro k
    simp only [zero_add, zero_sub, smul_add, smul_sub, smul_smul, inner_add_right,
      inner_sub_right, inner_smul_right, inner_eB]
    by_cases hk1 : k = 1
    · subst hk1; simp only [if_true, if_false, (by omega : (1 : ℤ) ≠ -1)]; ring
    · by_cases hkm1 : k = -1
      · subst hkm1; simp only [if_true, if_false, (by omega : (-1 : ℤ) ≠ 1)]; ring
      · simp only [if_neg hk1, if_neg hkm1, mul_zero, add_zero, sub_zero]

lemma h1_vanishes_all_irred_subquotients
    (W : Type) [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [LocallyConvexSpace ℝ W] [T2Space W]
    [DistribMulAction SL2R W] [SMulCommClass SL2R ℂ W] [ContinuousSMul SL2R W]
    (hsub : OMA.S_mo_199129.IsClosedGSubquotient SL2R VSpace W)
    (hirr : OMA.S_mo_199129.IsTopologicallyIrreducible SL2R W) :
    OMA.S_mo_199129.H1RelativeVanishes W slExp so2 := by
  rcases hsub with ⟨U₁, U₂, h₁, h₂, hle, q, hq_quot, hq_ker, hq_eq⟩
  have hne : U₁ ≠ U₂ := by
    intro heq; subst heq
    haveI := hirr.1
    rcases exists_ne (0 : W) with ⟨w, hw⟩
    rcases hq_quot.surjective w with ⟨u, rfl⟩
    have hu : u ∈ LinearMap.ker q := by rw [hq_ker]; exact u.2
    exact hw hu
  rcases subquotient_summand h₁ h₂ hle hne with ⟨n₀, hfull₂, horth₁⟩
  let j : H0 →ₗ[ℂ] U₂ :=
    { toFun := fun u => ⟨lp.single 2 n₀ u, hfull₂ u⟩
      map_add' := fun a b => Subtype.ext (by ext n; by_cases h : n = n₀ <;> simp [lp.single_apply, h])
      map_smul' := fun c a => Subtype.ext <| by
        ext n; by_cases h : n = n₀ <;> simp [lp.single_apply, h] }
  have hj_cont : Continuous j :=
    ((lp.isometry_single (E := fun _ : ℕ => H0) (p := 2) n₀).continuous).subtype_mk hfull₂
  let Φ : H0 →ₗ[ℂ] W := q.comp j
  have hΦ_cont : Continuous Φ := hq_quot.continuous.comp hj_cont
  have hΦ_eq : ∀ (g : SL2R) (u : H0), Φ (actL2 (μSeq n₀) g u) = g • Φ u := by
    intro g u

    have hq1 := hq_eq g (j u)
    have hj1 : (⟨g • (j u).1, h₂.2 g (j u).1 (j u).2⟩ : U₂) = j (actL2 (μSeq n₀) g u) := Subtype.ext (by ext n; by_cases h : n = n₀ <;> simp [j, vspace_smul_apply, lp.single_apply, h])
    rw [hj1] at hq1; exact hq1
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hmem : j u ∈ U₁.comap U₂.subtype := hq_ker ▸ hu
    have h0 := horth₁ (lp.single 2 n₀ u) hmem
    simpa [lp.single_apply] using h0
  let pr : U₂ → H0 := fun x => x.1 n₀
  have hpr_cont : Continuous pr := by
    have hev : Continuous (fun v : VSpace => v n₀) :=
      continuous_iff_continuousAt.mpr fun v =>
        Metric.continuousAt_iff.mpr fun ε hε =>
          ⟨ε, hε, fun v' hv' => by
            rw [dist_eq_norm] at hv' ⊢
            exact lt_of_le_of_lt (lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) (v' - v) n₀) hv'⟩
    exact hev.comp continuous_subtype_val
  let S : Submodule ℂ W := LinearMap.range Φ
  have hpre : q ⁻¹' (S : Set W) = {x : U₂ | x - j (pr x) ∈ U₁.comap U₂.subtype} := by
    ext x; constructor
    · rintro ⟨u, hu⟩
      have hker : x - j u ∈ LinearMap.ker q := by rw [LinearMap.mem_ker, map_sub]; change q x - Φ u = 0; rw [hu, sub_self]
      rw [hq_ker] at hker
      have hpru : pr x = u := by
        have h0 : (x - j u).1 n₀ = 0 := horth₁ (x - j u).1 hker
        change x.1 n₀ - (lp.single 2 n₀ u : VSpace) n₀ = 0 at h0
        rw [lp.single_apply_self] at h0
        exact sub_eq_zero.mp h0
      change x - j (pr x) ∈ U₁.comap U₂.subtype
      rwa [hpru]
    · intro hx
      refine ⟨pr x, ?_⟩
      have hker : x - j (pr x) ∈ LinearMap.ker q := hq_ker ▸ hx
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
      exact hker.symm
  have hS_closed : IsClosed (S : Set W) := by
    rw [← hq_quot.isClosed_preimage, hpre]
    have hc : Continuous (fun x : U₂ => (x - j (pr x)).1) :=
      continuous_subtype_val.comp (continuous_id.sub (hj_cont.comp hpr_cont))
    exact h₁.1.preimage hc
  have hS_inv : ∀ (g : SL2R) (w : W), w ∈ S → g • w ∈ S := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨actL2 (μSeq n₀) g u, hΦ_eq g u⟩
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have h0 : Φ (eB 0) = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨eB 0, rfl⟩)
    have he0 : eB 0 = 0 := hΦ_inj (by rwa [map_zero])
    have := norm_eB 0
    change ‖eB 0‖ = 1 at this; simp [he0] at this
  have hS_top : S = ⊤ := (hirr.2 S ⟨hS_closed, hS_inv⟩).resolve_left hS_ne
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp hS_top
  let e : H0 ≃ W := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hinv_cont : Continuous e.symm := by
    rw [hq_quot.continuous_iff]
    refine hpr_cont.congr fun x => ?_
    apply hΦ_inj
    change Φ (pr x) = e (e.symm (q x))
    rw [e.apply_symm_apply]
    have hx : q x ∈ S := hS_top.symm ▸ trivial
    have hmem : x - j (pr x) ∈ LinearMap.ker q := hq_ker ▸ (by
      have : x ∈ q ⁻¹' (S : Set W) := hx
      rwa [hpre] at this)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
    exact hmem.symm
  have hhomeo : IsHomeomorph Φ :=
    ⟨hΦ_cont, (Homeomorph.mk e hΦ_cont hinv_cont).isOpenMap, ⟨hΦ_inj, hΦ_surj⟩⟩
  exact h1_vanishes_summand n₀ Φ hhomeo hΦ_eq

/-! #### Non-vanishing of `H¹(g, k; V)` and final disproof -/

lemma summable_inv_succ_sq : Summable (fun n : ℕ => ‖(1 / ((n : ℂ) + 1))‖ ^ 2) := by
  have heq : (fun n : ℕ => ‖(1 / ((n : ℂ) + 1))‖ ^ 2) =
      fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    ext n
    have h : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [one_div, norm_inv, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_pow, one_div]
  rw [heq]
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hs).congr fun n => by push_cast; rfl

lemma not_h1_vanishes_VSpace : ¬ OMA.S_mo_199129.H1RelativeVanishes VSpace slExp so2 := by
  let aSeq : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
  let cP : VSpace := mkSingleMode 1 aSeq summable_inv_succ_sq
  let cM : VSpace := mkSingleMode (-1) aSeq summable_inv_succ_sq
  let fH : VSpace := (2 : ℂ)⁻¹ • (cP + cM)
  let fS : VSpace := (-(2 : ℂ)⁻¹ * Complex.I) • (cP - cM)
  let f : sl2 → VSpace := fun X =>
    ((X.1 0 0 : ℝ) : ℂ) • fH + (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) • fS
  have hc_coc : OMA.S_mo_199129.IsRelativeOneCocycle slExp so2 f := by
    have hsm_f : ∀ X : sl2, OMA.S_mo_199129.IsSmoothVector slExp (f X) := by
      intro X
      let cF : ℤ → ℕ → ℂ := fun m n =>
        if m = 1 then
          (((X.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ +
            (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n
        else if m = -1 then
          (((X.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ -
            (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n
        else 0
      have hcF : ∀ m ∈ ({1, -1} : Finset ℤ), Summable (fun n : ℕ => ‖cF m n‖ ^ 2) := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact (summable_inv_succ_sq.mul_left _).congr fun n => by dsimp only [cF]; rw [if_pos rfl, norm_mul, mul_pow]
        · rw [Finset.mem_singleton.mp hm']
          exact (summable_inv_succ_sq.mul_left _).congr fun n => by dsimp only [cF]; rw [if_neg (by omega), if_pos rfl, norm_mul, mul_pow]
      refine Eq.subst (motive := OMA.S_mo_199129.IsSmoothVector slExp) (lp.ext (funext fun n => Eq.symm ?_)) (isSmoothVector_mkFinModes {1, -1} cF hcF)
      let x0 : ℂ := ((X.1 0 0 : ℝ) : ℂ)
      let xs : ℂ := (((X.1 0 1 + X.1 1 0) / 2 : ℝ) : ℂ)
      have hl : (f X) n = (x0 * (2 : ℂ)⁻¹ * aSeq n + xs * (-(2 : ℂ)⁻¹ * Complex.I) * aSeq n) • eB 1 +
          (x0 * (2 : ℂ)⁻¹ * aSeq n - xs * (-(2 : ℂ)⁻¹ * Complex.I) * aSeq n) • eB (-1) := by
        change x0 • ((2 : ℂ)⁻¹ • (aSeq n • eB 1 + aSeq n • eB (-1))) +
            xs • ((-(2 : ℂ)⁻¹ * Complex.I) • (aSeq n • eB 1 - aSeq n • eB (-1))) = _
        apply ext_eB; intro k
        simp only [smul_add, smul_sub, smul_smul, inner_add_right, inner_sub_right,
          inner_smul_right, inner_eB]
        by_cases h1 : k = 1
        · subst h1; simp only [if_true, if_false, (by omega : (1 : ℤ) ≠ -1)]; ring
        · by_cases hm1 : k = -1
          · subst hm1; simp only [if_true, if_false, (by omega : (-1 : ℤ) ≠ 1)]; ring
          · simp only [if_neg h1, if_neg hm1, mul_zero, add_zero, sub_zero]
      have hr : (mkFinModes {1, -1} cF hcF) n =
          ((x0 * (2 : ℂ)⁻¹ + xs * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n) • eB 1 +
          ((x0 * (2 : ℂ)⁻¹ - xs * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n) • eB (-1) := by
        rw [mkFinModes_apply, Finset.sum_pair (by omega : (1 : ℤ) ≠ -1)]
        dsimp only [cF, x0, xs]; rw [if_pos rfl, if_neg (by omega), if_pos rfl]
      rw [hl, hr, add_mul, sub_mul]
    have hact_f : ∀ (X Y : sl2), ∃ w : VSpace,
        OMA.S_mo_199129.HasInfAction slExp X (f Y) w ∧
        ∀ n : ℕ, w n =
          ((((Y.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ +
              (((Y.1 0 1 + Y.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n) •
            infBasis (μSeq n) X 1 +
          ((((Y.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ -
              (((Y.1 0 1 + Y.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)) * aSeq n) •
            infBasis (μSeq n) X (-1) := by
      intro X Y
      let α : ℂ := ((Y.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ +
        (((Y.1 0 1 + Y.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)
      let β : ℂ := ((Y.1 0 0 : ℝ) : ℂ) * (2 : ℂ)⁻¹ -
        (((Y.1 0 1 + Y.1 1 0) / 2 : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ * Complex.I)
      let cF : ℤ → ℕ → ℂ := fun m n =>
        if m = 1 then α * aSeq n else if m = -1 then β * aSeq n else 0
      have hcF : ∀ m ∈ ({1, -1} : Finset ℤ), Summable (fun n : ℕ => ‖cF m n‖ ^ 2) := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact (summable_inv_succ_sq.mul_left _).congr fun n => by dsimp only [cF]; rw [if_pos rfl, norm_mul, mul_pow]
        · rw [Finset.mem_singleton.mp hm']
          exact (summable_inv_succ_sq.mul_left _).congr fun n => by dsimp only [cF]; rw [if_neg (by omega), if_pos rfl, norm_mul, mul_pow]
      have hfY : f Y = mkFinModes {1, -1} cF hcF := by
        ext n
        let y0 : ℂ := ((Y.1 0 0 : ℝ) : ℂ)
        let ys : ℂ := (((Y.1 0 1 + Y.1 1 0) / 2 : ℝ) : ℂ)
        have hl : (f Y) n = (y0 * (2 : ℂ)⁻¹ * aSeq n + ys * (-(2 : ℂ)⁻¹ * Complex.I) * aSeq n) • eB 1 +
            (y0 * (2 : ℂ)⁻¹ * aSeq n - ys * (-(2 : ℂ)⁻¹ * Complex.I) * aSeq n) • eB (-1) := by
          change y0 • ((2 : ℂ)⁻¹ • (aSeq n • eB 1 + aSeq n • eB (-1))) +
              ys • ((-(2 : ℂ)⁻¹ * Complex.I) • (aSeq n • eB 1 - aSeq n • eB (-1))) = _
          apply ext_eB; intro k
          simp only [smul_add, smul_sub, smul_smul, inner_add_right, inner_sub_right,
            inner_smul_right, inner_eB]
          by_cases h1 : k = 1
          · subst h1; simp only [if_true, if_false, (by omega : (1 : ℤ) ≠ -1)]; ring
          · by_cases hm1 : k = -1
            · subst hm1; simp only [if_true, if_false, (by omega : (-1 : ℤ) ≠ 1)]; ring
            · simp only [if_neg h1, if_neg hm1, mul_zero, add_zero, sub_zero]
        have hr : (mkFinModes {1, -1} cF hcF) n = (α * aSeq n) • eB 1 + (β * aSeq n) • eB (-1) := by
          rw [mkFinModes_apply, Finset.sum_pair (by omega : (1 : ℤ) ≠ -1)]
          dsimp only [cF]; rw [if_pos rfl, if_neg (by omega), if_pos rfl]
        rw [hl, hr]; dsimp only [α, β, y0, ys]; rw [add_mul, sub_mul]
      refine ⟨_, hfY ▸ hasInfAction_mkFinModes {1, -1} cF hcF X, fun n => ?_⟩
      simp [mkFinModes_apply, stepCoeff_sum, cF, α, β,
        Finset.sum_pair (by omega : (1 : ℤ) ≠ -1)]
    refine ⟨?_, ?_, hsm_f, ?_, ?_⟩
    · intro X Y
      have ha : ∀ i j, (X + Y).1 i j = X.1 i j + Y.1 i j := fun _ _ => rfl
      simp only [f, ha]; push_cast
      rw [show ((X.1 0 1 : ℂ) + Y.1 0 1 + (X.1 1 0 + Y.1 1 0)) / 2 =
        (X.1 0 1 + X.1 1 0) / 2 + (Y.1 0 1 + Y.1 1 0) / 2 by ring]; module
    · intro r X
      have hs : ∀ i j, (r • X).1 i j = r * X.1 i j := fun _ _ => rfl
      simp only [f, hs]; push_cast
      rw [show ((r : ℂ) * X.1 0 1 + r * X.1 1 0) / 2 =
        r * ((X.1 0 1 + X.1 1 0) / 2) by ring]; module
    · intro Z hZ
      rcases (mem_so2_iff_bJ Z).mp hZ with ⟨r, rfl⟩
      have hs : ∀ i j, (r • bJ).1 i j = r * bJ.1 i j := fun _ _ => rfl
      have h00 : (r • bJ).1 0 0 = 0 := by simp [hs, bJ]
      have h01 : ((r • bJ).1 0 1 + (r • bJ).1 1 0) / 2 = 0 := by simp [hs, bJ]
      dsimp only [f]; rw [h00, h01, Complex.ofReal_zero, zero_smul, zero_smul, add_zero]
    · intro X Y u v hu hv
      rcases hact_f X Y with ⟨u', hu', hu'n⟩
      rcases hact_f Y X with ⟨v', hv', hv'n⟩
      rw [tendsto_nhds_unique hu hu', tendsto_nhds_unique hv hv']
      apply lp.ext; funext n
      have hXtr : X.1 0 0 + X.1 1 1 = 0 := by have h : X.1.trace = 0 := X.2; rw [Matrix.trace_fin_two] at h; exact h
      have hYtr : Y.1 0 0 + Y.1 1 1 = 0 := by have h : Y.1.trace = 0 := Y.2; rw [Matrix.trace_fin_two] at h; exact h
      have hX11 : X.1 1 1 = -X.1 0 0 := by linarith
      have hY11 : Y.1 1 1 = -Y.1 0 0 := by linarith
      have hbr00 : (⁅X, Y⁆ : sl2).1 0 0 = X.1 0 1 * Y.1 1 0 - Y.1 0 1 * X.1 1 0 := by
        change (X.1 * Y.1 - Y.1 * X.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hbr_s : ((⁅X, Y⁆ : sl2).1 0 1 + (⁅X, Y⁆ : sl2).1 1 0) / 2 =
          X.1 0 0 * (Y.1 0 1 - Y.1 1 0) - Y.1 0 0 * (X.1 0 1 - X.1 1 0) := by
        change ((X.1 * Y.1 - Y.1 * X.1) 0 1 + (X.1 * Y.1 - Y.1 * X.1) 1 0) / 2 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11]; ring
      apply ext_eB; intro k
      simp only [lp.coeFn_sub, lp.coeFn_zero, Pi.sub_apply, Pi.zero_apply, hu'n, hv'n,
        f, fH, fS, cP, cM, mkSingleMode, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hbr00, hbr_s, infBasis,
        inner_sub_right, inner_add_right, inner_smul_right, inner_zero_right, inner_eB]
      have h11 : (1 + 1 : ℤ) = 2 := rfl
      have h10 : (1 - 1 : ℤ) = 0 := rfl
      have hm10 : (-1 + 1 : ℤ) = 0 := rfl
      have hm12 : (-1 - 1 : ℤ) = -2 := rfl
      simp only [h11, h10, hm10, hm12]
      by_cases hk2 : k = 2
      · subst hk2; simp only [if_true, if_false, reduceCtorEq, (by omega : (2 : ℤ) ≠ 1), (by omega : (2 : ℤ) ≠ 0), (by omega : (2 : ℤ) ≠ -1), (by omega : (2 : ℤ) ≠ -2), mul_zero, mul_one, add_zero, zero_add, sub_zero]; push_cast; ring
      · by_cases hk1 : k = 1
        · subst hk1; simp only [if_true, if_false, (by omega : (1 : ℤ) ≠ 2), (by omega : (1 : ℤ) ≠ 0), (by omega : (1 : ℤ) ≠ -1), (by omega : (1 : ℤ) ≠ -2), mul_zero, mul_one, add_zero, zero_add, sub_zero]; push_cast
          linear_combination (aSeq n * (((X.1 1 0 : ℂ) - X.1 0 1) * (Y.1 0 1 + Y.1 1 0) - ((Y.1 1 0 : ℂ) - Y.1 0 1) * (X.1 0 1 + X.1 1 0)) / 4) * Complex.I_sq
        · by_cases hk0 : k = 0
          · subst hk0; simp only [if_true, if_false, (by omega : (0 : ℤ) ≠ 2), (by omega : (0 : ℤ) ≠ 1), (by omega : (0 : ℤ) ≠ -1), (by omega : (0 : ℤ) ≠ -2), mul_zero, mul_one, add_zero, zero_add, sub_zero]; push_cast; ring
          · by_cases hkm1 : k = -1
            · subst hkm1; simp only [if_true, if_false, (by omega : (-1 : ℤ) ≠ 2), (by omega : (-1 : ℤ) ≠ 1), (by omega : (-1 : ℤ) ≠ 0), (by omega : (-1 : ℤ) ≠ -2), mul_zero, mul_one, add_zero, zero_add, sub_zero]; push_cast
              linear_combination (aSeq n * (((X.1 1 0 : ℂ) - X.1 0 1) * (Y.1 0 1 + Y.1 1 0) - ((Y.1 1 0 : ℂ) - Y.1 0 1) * (X.1 0 1 + X.1 1 0)) / 4) * Complex.I_sq
            · by_cases hkm2 : k = -2
              · subst hkm2; simp only [if_true, if_false, (by omega : (-2 : ℤ) ≠ 2), (by omega : (-2 : ℤ) ≠ 1), (by omega : (-2 : ℤ) ≠ 0), (by omega : (-2 : ℤ) ≠ -1), mul_zero, mul_one, add_zero, zero_add, sub_zero]; push_cast; ring
              · simp only [if_neg hk2, if_neg hk1, if_neg hk0, if_neg hkm1, if_neg hkm2, mul_zero, add_zero, sub_zero]
  intro hvan
  rcases hvan f hc_coc with ⟨v, _, hv_k, hv_act⟩
  have hvJ : OMA.S_mo_199129.HasInfAction slExp bJ v 0 :=
    hv_k bJ (by rw [mem_so2_iff_bJ]; exact ⟨1, by simp⟩)
  have hvH : OMA.S_mo_199129.HasInfAction slExp bH v fH := by
    have hf1 : f bH = fH := by
      dsimp only [f, bH]; norm_num
    simpa only [hf1] using hv_act bH
  have hvS : OMA.S_mo_199129.HasInfAction slExp bS v fS := by
    have hf2 : f bS = fS := by
      dsimp only [f, bS]; norm_num
    simpa only [hf2] using hv_act bS
  have hcoord_act : ∀ (X : sl2) (w : VSpace) (n : ℕ),
      OMA.S_mo_199129.HasInfAction slExp X v w →
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • X)) (v n) - v n))
        (𝓝[≠] 0) (𝓝 (w n)) := by
    intro X w n h
    let pr : VSpace →L[ℂ] H0 :=
      { toFun := fun u => u n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_iff_continuousAt.mpr fun u =>
          Metric.continuousAt_iff.mpr fun ε hε =>
            ⟨ε, hε, fun u' hu' => lt_of_le_of_lt
              (by simpa [dist_eq_norm] using lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) (u' - u) n) hu'⟩ }
    exact (pr.continuous.tendsto w).comp h
  have hvn_eq : ∀ n : ℕ, v n = ⟪eB 0, v n⟫_ℂ • eB 0 := by
    intro n
    have hJ := hcoord_act bJ 0 n hvJ
    apply ext_eB
    intro m
    by_cases hm : m = 0
    · subst hm; rw [inner_smul_right, inner_eB, if_pos rfl, mul_one]
    · have h1 : Filter.Tendsto
          (fun t : ℝ => ⟪eB m, ((t⁻¹ : ℝ) : ℂ) •
            (actL2 (μSeq n) (slExp (t • bJ)) (v n) - v n)⟫_ℂ)
          (𝓝[≠] 0) (𝓝 0) := by
        have h0 : Filter.Tendsto
            ((innerSL ℂ (eB m)) ∘ fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • bJ)) (v n) - v n))
            (𝓝[≠] 0) (𝓝 ((innerSL ℂ (eB m)) 0)) :=
          ((innerSL ℂ (eB m)).continuous.tendsto (0 : H0)).comp hJ
        rw [map_zero] at h0
        exact h0.congr fun _ => rfl
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)))
          (-2 * (m : ℂ) * Complex.I) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
          (-(2 * (m : ℂ) * Complex.I))).cexp)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only [id]; congr 1; ring)).congr_deriv
          (by simp)
      have h2 : Filter.Tendsto
          (fun t : ℝ => (((t⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) - 1)) * ⟪eB m, v n⟫_ℂ)
          (𝓝[≠] 0) (𝓝 ((-2 * (m : ℂ) * Complex.I) * ⟪eB m, v n⟫_ℂ)) :=
        (hd.tendsto_slope_zero.mul_const ⟪eB m, v n⟫_ℂ).congr fun t => by simp [smul_eq_mul, sub_zero]
      have h2' : Filter.Tendsto
          (fun t : ℝ => ⟪eB m, ((t⁻¹ : ℝ) : ℂ) •
            (actL2 (μSeq n) (slExp (t • bJ)) (v n) - v n)⟫_ℂ)
          (𝓝[≠] 0) (𝓝 ((-2 * (m : ℂ) * Complex.I) * ⟪eB m, v n⟫_ℂ)) := by
        refine h2.congr fun t => ?_
        rw [slExp_smul_bJ, inner_smul_right, inner_sub_right]
        let T : H0 →ₗᵢ[ℂ] H0 :=
          { (actL2 (μSeq n) (rotSL t)).toLinearMap with
            norm_map' := actL2_rotSL_norm (μSeq_mem n) t }
        have hTe : T (actL2 (μSeq n) (rotSL (-t)) (eB m)) = eB m := by
          change actL2 (μSeq n) (rotSL t) (actL2 (μSeq n) (rotSL (-t)) (eB m)) = eB m
          rw [← actL2_mul (μSeq_mem n), ← rotSL_add, add_neg_cancel]
          have h0 : rotSL 0 = 1 := by
            apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, rotMat]
          rw [h0, actL2_one (μSeq_mem n)]
        have hadj : ⟪eB m, actL2 (μSeq n) (rotSL t) (v n)⟫_ℂ =
            Complex.exp (-(2 * (m : ℂ) * (t : ℂ) * Complex.I)) * ⟪eB m, v n⟫_ℂ := by
          calc ⟪eB m, actL2 (μSeq n) (rotSL t) (v n)⟫_ℂ
            _ = ⟪T (actL2 (μSeq n) (rotSL (-t)) (eB m)), T (v n)⟫_ℂ := by rw [hTe]; rfl
            _ = ⟪actL2 (μSeq n) (rotSL (-t)) (eB m), v n⟫_ℂ := T.inner_map_map _ _
            _ = _ := by
                rw [actL2_rotSL_eB (μSeq_mem n), inner_smul_left, ← Complex.exp_conj]
                congr 2; simp only [map_neg, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg, Complex.ofReal_neg]; ring
        rw [hadj]; ring
      have heq := tendsto_nhds_unique h2' h1
      have h0 : ⟪eB m, v n⟫_ℂ = 0 :=
        (mul_eq_zero.mp heq).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm)) Complex.I_ne_zero)
      rw [h0, inner_smul_right, (by rw [inner_eB, if_neg hm] : ⟪eB m, _⟫_ℂ = 0),
        mul_zero]
  have hnorm_ge : ∀ n : ℕ, (1 : ℝ) ≤ ‖v n‖ := by
    intro n
    set b : ℂ := ⟪eB 0, v n⟫_ℂ
    have hH1 := hcoord_act bH fH n hvH
    have hH2 : Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • bH)) (v n) - v n))
        (𝓝[≠] 0) (𝓝 (b • infBasis (μSeq n) bH 0)) := by
      rcases uniform_deriv_eB 0 bH with ⟨δ, hδ, C, hC, hub⟩
      have hb0 : Filter.Tendsto
          (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • bH)) (eB 0) - eB 0))
          (𝓝[≠] 0) (𝓝 (infBasis (μSeq n) bH 0)) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        refine ⟨min δ (ε / (C + 1)), lt_min hδ (by positivity), fun t ht0 htd => ?_⟩
        rw [Real.dist_eq, sub_zero] at htd; rw [dist_eq_norm]
        have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
        calc _ ≤ C * |t| := hub _ (μSeq_mem n) t htne (lt_of_lt_of_le htd (min_le_left _ _)).le
          _ ≤ (C + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
          _ < (C + 1) * (ε / (C + 1)) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le htd (min_le_right _ _)) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact (hb0.const_smul b).congr fun t => by
        conv_rhs => rw [hvn_eq n]
        change b • _ = ((t⁻¹ : ℝ) : ℂ) • (actL2 (μSeq n) (slExp (t • bH)) (b • eB 0) - b • eB 0)
        simp only [map_smul, smul_sub, smul_comm b ((t⁻¹ : ℝ) : ℂ)]
    have hfHn : fH n = b • infBasis (μSeq n) bH 0 := tendsto_nhds_unique hH1 hH2
    have hi := congrArg (fun x : H0 => ⟪eB 1, x⟫_ℂ) hfHn
    have he11 : ⟪eB 1, eB 1⟫_ℂ = 1 := by rw [inner_eB, if_pos rfl]
    have he1m1 : ⟪eB 1, eB (-1)⟫_ℂ = 0 :=
      (@fourierBasis Real.pi instFactPiPos).orthonormal.2 (by omega)
    simp only [fH, cP, cM, mkSingleMode, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply,
      Pi.add_apply, infBasis_bH, Int.cast_zero, mul_zero, add_zero, sub_zero, zero_add,
      zero_sub, inner_smul_right, inner_add_right, he11, he1m1, mul_one, mul_zero,
      add_zero] at hi
    have hb_eq : b = (((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) := by
      have hμ : (μSeq n : ℂ) = 1 / ((n : ℂ) + 2) := by unfold μSeq; push_cast; rfl
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
      have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne'
      have hmul : b * (μSeq n : ℂ) = 1 / ((n : ℂ) + 1) := by
        have hi' : (2 : ℂ)⁻¹ * (aSeq n) = b * ((μSeq n : ℂ) / 2) := hi
        have hlin : b * (μSeq n : ℂ) = aSeq n := by linear_combination -2 * hi'
        exact hlin
      rw [hμ] at hmul
      push_cast
      field_simp [hn1, hn2] at hmul ⊢; linear_combination hmul
    rw [hvn_eq n, norm_smul, norm_eB 0, mul_one]
    change 1 ≤ ‖b‖
    rw [hb_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_le_div (by positivity)]; linarith
  have ht0 := ((memℓp_two_iff _).mp v.2).tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp ht0 (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  have hge := hnorm_ge N
  nlinarith

lemma sl2_isRealSemisimpleLieData :
    OMA.S_mo_199129.IsRealSemisimpleLieData iwI SO2 so2 slExp slAd := by
  refine ⟨⟨sl2ToIwE, ?_, slExp_local_diffeo, slAd_deriv⟩,
    slExp_zero, slExp_add_smul, slExp_conj, isCompact_SO2, SO2_maximal_compact, mem_so2_iff_exp⟩
  apply contMDiff_to_sl2
  let embCLM : IwE →L[ℝ] M2 :=
    LinearMap.toContinuousLinearMap (sl2.subtype.comp sl2ToIwE.symm.toLinearMap)
  intro i j
  let π : M2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (π.contDiff.comp (contDiff_exp_m2.comp embCLM.contDiff)).contMDiff

theorem disproof_main : ¬ (type_of% @OMA.S_mo_199129.main) := by
  intro h
  exact not_h1_vanishes_VSpace
    (h IwE IwH SL2R iwI SO2 sl2 so2 slExp slAd sl2_isRealSemisimpleLieData
      VSpace h1_vanishes_all_irred_subquotients)

end Mo199129

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199129.main) :=
  Mo199129.disproof_main
