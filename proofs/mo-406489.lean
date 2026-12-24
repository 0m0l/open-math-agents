import OMAStatements.S_mo_406489
import Mathlib

/-
Adapted from Jose Antonio Lara Benitez, A counterexample to the MMSE conjecture (2026),
https://github.com/JALB-epsilon/mmse-conjecture-counterexample
(commit cc40b3dec894d8363258455f2de759341b1586d5), Lean namespace MMSE.
Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0

Changes: the 183 modules in the import closure of UNormalized and MCanonical are concatenated in
dependency order with imports replaced by import Mathlib; comments, declarations not needed for
the final theorem and empty sections are removed, and local identifiers are shortened, to fit
the proof-size limit; about twenty proofs are adjusted for the pinned Lean and Mathlib versions;
countable_counterexample is copied from UCounterexample; and the final theorem transfers it to
the statement below (noise level t corresponds to signal-to-noise ratio 1/t, and t = 0 is
handled directly).
-/

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}
abbrev vak := gaussianReal 0 1
def K (s x y : ℝ) : ℝ := gaussianPDFReal (√s*x) 1 y
def obs (X Z : Ω → ℝ) (s : ℝ) := fun ω => √s*X ω + Z ω
def zab (P : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) :=
  P[X | MeasurableSpace.comap (obs X Z s) inferInstance]
def win (P : Measure Ω) (X Z : Ω → ℝ) (s : ℝ) :=
  ∫ ω, (X ω-zab P X Z s ω)^2 ∂P
def cost (μ : Measure ℝ) (s y v : ℝ) :=
  ∫ x : ℝ, K s x y*(x-v)^2 ∂μ
def average (μ : Measure ℝ) (s y : ℝ) :=
  (∫ x : ℝ, K s x y*x ∂μ)/(∫ x : ℝ, K s x y ∂μ)
def risk (μ : Measure ℝ) (s y : ℝ) := cost μ s y (average μ s y)
def mmse (μ : Measure ℝ) (s : ℝ) := ∫ y, risk μ s y
structure Channel (P : Measure Ω) (X Z : Ω → ℝ) (μ : Measure ℝ) : Prop where
  input : HasLaw X μ P
  gaussian : HasLaw Z vak P
  indep : IndepFun X Z P
  measurable : Measurable X
  xay : Measurable Z
  finite : Integrable (fun x : ℝ => x^2) μ
lemma vcd (s x y : ℝ) : 0 < K s x y := gaussianPDFReal_pos _ _ _ one_ne_zero
lemma xiw (s : ℝ) : Continuous (fun z : ℝ × ℝ => K s z.1 z.2) := by
  simp only [K,gaussianPDFReal,NNReal.coe_one,mul_one]
  fun_prop
lemma K_eq (s x y : ℝ) :
    K s x y = (√(2*π))⁻¹*Real.exp (-(y-√s*x)^2/2) := by
  simp [K,gaussianPDFReal]
lemma K_le (s x y : ℝ) : K s x y ≤ (√(2*π))⁻¹ := by
  rw [K_eq]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y-√s*x)]))
lemma vhl (s x : ℝ) : (∫ y, K s x y) = 1 :=
  integral_gaussianPDFReal_eq_one _ one_ne_zero
lemma zix (s x : ℝ) : Integrable (K s x) :=
  integrable_gaussianPDFReal _ _
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {f : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
lemma wfg (s x : ℝ) :
    vak.map (fun z => √s*x + z) = gaussianReal (√s*x) 1 := by
  simpa only [zero_add,vak] using gaussianReal_map_const_add (μ:=0) (v:=1) (√s*x)
lemma vci (hf : Measurable f) (s x : ℝ) :
    (∫ z, f (√s*x + z) ∂vak) = ∫ y, K s x y*f y := by
  rw [←integral_map (show AEMeasurable (fun z : ℝ => √s*x + z) vak by fun_prop) hf.aestronglyMeasurable,
    wfg,integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl
lemma zif (hf : Measurable f) (s x : ℝ) :
    Integrable (fun z => f (√s*x + z)) vak ↔ Integrable (fun y => K s x y*f y) := by
  rw [←Function.comp_def (f:=f) (g:=fun z : ℝ => √s*x + z),
    ←integrable_map_measure hf.aestronglyMeasurable (by fun_prop),wfg,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF,smul_eq_mul,K]
def wce (s : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := F (z.1, √s*z.1+z.2)
def wb (s : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := K s z.1 z.2*F z
lemma vco (hf : Measurable F) (s : ℝ) : Measurable (wce s F) :=
  hf.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.1, √s*z.1+z.2)))
lemma xfo (hf : Measurable F) (s : ℝ) : Measurable (wb s F) :=
  (xiw s).measurable.mul hf
omit [IsProbabilityMeasure μ] in
lemma zbo (hf : Measurable F) (s : ℝ) :
    Integrable (wce s F) (μ.prod vak) ↔ Integrable (wb s F) (μ.prod volume) := by
  have hx (x : ℝ) : Measurable (fun y => F (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [integrable_prod_iff (vco hf _).aestronglyMeasurable,
    integrable_prod_iff (xfo hf _).aestronglyMeasurable]
  refine and_congr (eventually_congr (ae_of_all _ fun x => zif (hx x) _ _)) ?_
  have he (x : ℝ) : (∫ z, ‖wce s F (x,z)‖ ∂vak) = ∫ y, ‖wb s F (x,y)‖ := by
    unfold wce wb
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (vcd _ _ _)]
    exact vci (hx x).abs s x
  simp only [he]
lemma wfh (hf : Measurable F) (hi : Integrable (wce s F) (μ.prod vak)) :
    (∫ z, wce s F z ∂μ.prod vak) = ∫ y, ∫ x, K s x y*F (x,y) ∂μ := by
  have hj := (zbo hf s).mp hi
  change _ = ∫ y, ∫ x, wb s F (x,y) ∂μ
  rw [←integral_prod_symm _ hj,integral_prod _ hj,integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x =>
    vci (hf.comp (measurable_const.prodMk measurable_id)) s x)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}
namespace Channel
variable (C : Channel P X Z μ)
include C
omit [IsProbabilityMeasure μ] in
lemma zio : P.map (fun ω => (X ω,Z ω)) = μ.prod vak := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map C.measurable.aemeasurable
    C.xay.aemeasurable).mp C.indep,C.input.map_eq,C.gaussian.map_eq]
lemma transform (s : ℝ) {F : ℝ × ℝ → ℝ} (hf : Measurable F)
    (hi : Integrable (fun ω => F (X ω,obs X Z s ω)) P) :
    Integrable (fun y => ∫ x, K s x y*F (x,y) ∂μ) ∧
    (∫ ω, F (X ω,obs X Z s ω) ∂P) = ∫ y, ∫ x, K s x y*F (x,y) ∂μ := by
  have hv := (C.measurable.prodMk C.xay).aemeasurable (μ:=P)
  have hj : Integrable (wce s F) (μ.prod vak) := by
    rw [←C.zio,integrable_map_measure (vco hf _).aestronglyMeasurable hv]
    exact hi
  refine ⟨((zbo hf _).mp hj).integral_prod_right,?_⟩
  rw [←wfh hf hj,←C.zio,integral_map hv (vco hf _).aestronglyMeasurable]
  rfl
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma way (s : ℝ) : Measurable (obs X Z s) :=
  (measurable_const.mul C.measurable).add C.xay
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma square : MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq C.measurable.aestronglyMeasurable]
  have hi := C.finite
  rw [←C.input.map_eq,integrable_map_measure (by fun_prop) C.measurable.aemeasurable] at hi
  exact hi
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma vdx (s : ℝ) :
    Integrable (fun ω => (X ω-zab P X Z s ω)^2) P := by
  have hv : MemLp (zab P X Z s) 2 P := MemLp.condExp (by norm_num) C.square
  have hh := C.square.sub hv
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
omit [IsProbabilityMeasure μ] in
lemma residual (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ ω in obs X Z s ⁻¹' A, X ω-zab P X Z s ω ∂P = 0 := by
  have hx := C.square.integrable (by norm_num)
  have hv : Integrable (zab P X Z s) P := integrable_condExp
  have ht := (C.way s).comap_le
  have hh : MeasurableSet[MeasurableSpace.comap (obs X Z s) inferInstance] (obs X Z s ⁻¹' A) :=
    ⟨A,hA,rfl⟩
  rw [integral_sub hx.integrableOn hv.integrableOn,zab,setIntegral_condExp ht hx hh,sub_self]
end Channel
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
omit [IsProbabilityMeasure μ] in
lemma xab {f : ℝ → ℝ} (hf : Integrable f μ) (s y : ℝ) :
    Integrable (fun x => K s x y*f x) μ := by
  have hm : Measurable (fun x : ℝ => K s x y) :=
    by simp only [K,gaussianPDFReal,NNReal.coe_one,mul_one]; fun_prop
  exact hf.bdd_mul (c:=(√(2*π))⁻¹) (f:=fun x => K s x y) hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (vcd _ _ _)]
    exact K_le s x y)
lemma xav (μ : Measure ℝ) [IsProbabilityMeasure μ] (s y : ℝ) :
    Integrable (fun x => K s x y) μ ∧ 0 < ∫ x, K s x y ∂μ := by
  have hi : Integrable (fun x => K s x y) μ := by
    simpa only [mul_one] using xab (integrable_const (μ:=μ) (1:ℝ)) s y
  refine ⟨hi,(integral_pos_iff_support_of_nonneg (fun x => (vcd s x y).le) hi).mpr ?_⟩
  rw [show Function.support (fun x => K s x y) = univ from
    eq_univ_of_forall fun x => (vcd s x y).ne',measure_univ]
  exact zero_lt_one
omit [IsProbabilityMeasure μ] in
lemma second (hi : Integrable (fun x : ℝ => x^2) μ) : MemLp (fun x : ℝ => x) 2 μ :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
lemma posterior (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    (∫ x, K s x y*(x-v) ∂μ) = 0 ↔ v = average μ s y := by
  have ha := xab ((second hi).integrable (by norm_num)) s y
  obtain ⟨hb,hp⟩ := xav μ s y
  simp only [mul_sub]
  rw [integral_sub ha (hb.mul_const v),integral_mul_const,average,eq_div_iff hp.ne',
    sub_eq_zero,mul_comm v,eq_comm]
lemma wco (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    Integrable (fun x => K s x y*(x-v)^2) μ := by
  apply xab
  have hh := (second hi).sub (memLp_const v)
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
lemma wbk (μ : Measure ℝ) (s y v : ℝ) : 0 ≤ cost μ s y v :=
  integral_nonneg fun x => mul_nonneg (vcd s x y).le (sq_nonneg _)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}
namespace Channel
variable (C : Channel P X Z μ)
include C
lemma zir (s : ℝ) :
    ∃ f : ℝ → ℝ, Measurable f ∧ zab P X Z s = f ∘ obs X Z s ∧
      (∀ᵐ y, f y = average μ s y) := by
  have hd : StronglyMeasurable[MeasurableSpace.comap (obs X Z s) inferInstance]
      (zab P X Z s) := stronglyMeasurable_condExp
  obtain ⟨f,hf,he⟩ := hd.exists_eq_measurable_comp
  refine ⟨f,hf.measurable,he,?_⟩
  let F : ℝ × ℝ → ℝ := fun z => z.1-f z.2
  have hm : Measurable F := measurable_fst.sub (hf.measurable.comp measurable_snd)
  have hi : Integrable (fun ω => F (X ω,obs X Z s ω)) P := by
    have hx := C.square.integrable (by norm_num)
    have hv : Integrable (zab P X Z s) P := integrable_condExp
    rw [he] at hv
    exact hx.sub hv
  let R := fun y => ∫ x, K s x y*(x-f y) ∂μ
  have hj : Integrable R := (C.transform s hm hi).1
  suffices hh : R =ᵐ[volume] 0 from hh.mono fun y hy =>
    (posterior C.finite s y (f y)).mp hy
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hj.integrableOn)
  intro A hA _
  let D : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  have hD : MeasurableSet D := measurable_snd hA
  have hx : (fun ω => (D.indicator F) (X ω,obs X Z s ω)) =
      (obs X Z s ⁻¹' A).indicator (fun ω => X ω-zab P X Z s ω) := by
    ext ω
    by_cases h : obs X Z s ω ∈ A
    · rw [indicator_of_mem (show (X ω,obs X Z s ω) ∈ D from h),
        indicator_of_mem (show ω ∈ obs X Z s ⁻¹' A from h),he]
      rfl
    rw [indicator_of_notMem (show (X ω,obs X Z s ω) ∉ D from h),
        indicator_of_notMem (show ω ∉ obs X Z s ⁻¹' A from h)]
  have hu : Integrable (fun ω => D.indicator F (X ω,obs X Z s ω)) P := by
    rw [hx,he]
    exact hi.indicator (C.way s hA)
  have hv := (C.transform s (hm.indicator hD) hu).2
  have hy : (fun y => ∫ x, K s x y*D.indicator F (x,y) ∂μ) = A.indicator R := by
    ext y
    by_cases h : y ∈ A <;> simp [indicator,D,h,R,F]
  change ∫ ω, (D.indicator F) (X ω,obs X Z s ω) ∂P = _ at hv
  rw [←integral_indicator hA,←hy]
  exact hv.symm.trans ((integral_congr_ae (Eventually.of_forall (congrFun hx))).trans
    ((integral_indicator (C.way s hA)).trans (C.residual s hA)))
lemma formula (s : ℝ) : Integrable (risk μ s) ∧ win P X Z s = mmse μ s := by
  obtain ⟨f,hf,he,ha⟩ := C.zir s
  have hi := C.vdx s
  rw [he] at hi
  let F : ℝ × ℝ → ℝ := fun z => (z.1-f z.2)^2
  have hm : Measurable F := (measurable_fst.sub (hf.comp measurable_snd)).pow_const 2
  obtain ⟨hj,hv⟩ := C.transform s hm hi
  have hg : (fun y => ∫ x, K s x y*F (x,y) ∂μ) =ᵐ[volume] risk μ s := by
    filter_upwards [ha] with y hy
    dsimp only [F]
    rw [hy]
    rfl
  rw [win,he]
  exact ⟨hj.congr hg,hv.trans (integral_congr_ae hg)⟩
end Channel
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z : Ω → ℝ}
lemma canonical (hi : Integrable (fun x : ℝ => x^2) μ) :
    Channel (μ.prod vak) Prod.fst Prod.snd μ := by
  refine ⟨⟨measurable_fst.aemeasurable,by simp⟩,⟨measurable_snd.aemeasurable,by simp⟩,
    ?_,measurable_fst,measurable_snd,hi⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable,show (fun z : ℝ × ℝ => (z.1,z.2)) = id by rfl]
  simp
lemma wcq (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (risk μ s) := ((canonical hi).formula s).1
lemma xgt (μ : Measure ℝ) (s y : ℝ) : 0 ≤ risk μ s y := wbk μ s y _
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
def ziz (R s : ℝ) := (√(2*π))⁻¹*Real.exp (-s*(R^2/2))
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
lemma wbz (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) :
    cost μ s y v = risk μ s y + (∫ x, K s x y ∂μ)*(average μ s y-v)^2 := by
  let u := average μ s y
  have h1 : Integrable (fun x => K s x y*(x-u)) μ :=
    xab (((second hi).integrable (by norm_num)).sub (integrable_const u)) s y
  have he : (fun x => K s x y*(x-v)^2) = fun x =>
      K s x y*(x-u)^2 + K s x y*(x-u)*(2*(u-v)) + K s x y*(u-v)^2 := by
    ext x
    ring
  have h2 : Integrable (fun x => K s x y*(x-u)^2 + K s x y*(x-u)*(2*(u-v))) μ :=
    (wco hi s y u).add (h1.mul_const _)
  rw [cost,he,integral_add h2 ((xav μ _ _).1.mul_const _),
    integral_add (wco hi _ _ _) (h1.mul_const _),integral_mul_const,
    (posterior hi s y u).mpr rfl,zero_mul,add_zero,integral_mul_const]
  rfl
lemma minimum (hi : Integrable (fun x : ℝ => x^2) μ) (s y v : ℝ) : risk μ s y ≤ cost μ s y v := by
  rw [wbz hi s y v]
  exact le_add_of_nonneg_right (mul_nonneg (xav μ s y).2.le (sq_nonneg _))
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
def density (z : ℝ) := (√(2*π))⁻¹*Real.exp (-z^2/2)
def tail (d z : ℝ) := density z*(8*z^2+2*d^2)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
def vhy (μ : Measure ℝ) (d : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ μ.support ∧ z.2 ∈ μ.support ∧ z.1 < z.2 ∧ z.2-z.1 < 2*d}
abbrev Edge (μ : Measure ℝ) (d : ℝ) := ↥(vhy μ d)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
open scoped unitInterval
abbrev Test := C(I,ℝ)
abbrev Action := Test →L[ℝ] ℝ
variable {F : Action} {g : Test} {R C q : ℝ} {n j k : ℕ}
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
open scoped unitInterval
variable {ι κ : Type*} {s h a b r x y c u v d q t T C : ℝ} {n m k : ℕ}
structure viy (ι : Type*) where
  a : ι → ℝ
  w : ι → ℝ
  r : ι → ℝ
  a_pos : ∀ i, 0 < a i
  xiz : ∀ i, 0 < w i
  summable : Summable w
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s a b c d h p q r t u v x y z : ℝ} {n m k i j : ℕ}
variable {δ R D α β A B : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
def vw (μ ν : Measure ℝ) : Prop :=
  ∃ b η : ℝ, (η = 1 ∨ η = -1) ∧ ν = μ.map (fun x => b+η*x)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}
def center (S : Finset ℝ) (w : ℝ → ℝ) := (∑ x ∈ S, w x*x)/(∑ x ∈ S, w x)
def xv (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) := ∑ x ∈ S, w x*(x-t)^2
def energy (S : Finset ℝ) (w : ℝ → ℝ) := xv S w (center S w)
lemma xeo (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    xv S w t = (∑ x ∈ S, w x*x^2)-2*(∑ x ∈ S, w x*x)*t+(∑ x ∈ S, w x)*t^2 := by
  rw [xv,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring
lemma zhf (hw : ∀ x ∈ S, 0 < w x) :
    center S w * (∑ x ∈ S, w x) = ∑ x ∈ S, w x*x := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  exact div_mul_cancel₀ _ (Finset.sum_pos hw h).ne'
lemma zck (hw : ∀ x ∈ S, 0 < w x) (t : ℝ) :
    xv S w t = energy S w+(∑ x ∈ S, w x)*(center S w-t)^2 := by
  rw [energy,xeo,xeo,←zhf hw]
  ring
lemma vbq (hw : ∀ x ∈ S, 0 < w x) (t : ℝ) : energy S w ≤ xv S w t := by
  rw [zck hw t]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg (fun x hx => (hw x hx).le))
    (sq_nonneg _))
lemma zhv (hw : ∀ x ∈ S, 0 < w x) : 0 ≤ energy S w :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx).le (sq_nonneg _)
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
variable {A B S : Finset ℝ} {w v : ℝ → ℝ} {x y z a b c d s u t l r : ℝ} {m n i j k : ℕ}
def wt (w : ℝ → ℝ) (s y x : ℝ) := w x*K s x y
def vn (S : Finset ℝ) (w : ℝ → ℝ) (s y : ℝ) := energy S (wt w s y)
def vdj (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ y, vn S w s y
lemma xbf (hw : ∀ x ∈ S, 0 < w x) (s y : ℝ) (x : ℝ) (hx : x ∈ S) :
    0 < wt w s y x := mul_pos (hw x hx) (vcd _ _ _)
lemma wgk (hw : ∀ x ∈ S, 0 < w x) (s y : ℝ) : 0 ≤ vn S w s y :=
  zhv (xbf hw _ _)
lemma xhm (S : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) : Measurable (vn S w s) := by
  unfold vn energy xv center wt K gaussianPDFReal
  fun_prop
lemma vhv (hw : ∀ x ∈ S, 0 < w x) (s : ℝ) : Integrable (vn S w s) := by
  have hi : Integrable (fun y => xv S (wt w s y) 0) :=
    integrable_finset_sum S (f:=fun x y => wt w s y x*(x-0)^2)
      fun x _ => ((zix s x).const_mul (w x)).mul_const _
  apply hi.mono' (xhm _ _ _).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (wgk hw s y)]
  exact vbq (xbf hw _ _) _
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
structure za where
  S : Finset ℝ
  w : ℝ → ℝ
  nonempty : S.Nonempty
  pos : ∀ x ∈ S, 0 < w x
  off : ∀ x, x ∉ S → w x = 0
namespace za
def total (P : za) := ∑ x ∈ P.S, P.w x
def moment (P : za) (j : ℕ) := ∑ x ∈ P.S, P.w x * x^j
def value (P : za) (s : ℝ) := vdj P.S P.w s
def xb (P : za) (x : ℝ) := Real.exp x * P.value (Real.exp x)
def wab (P Q : za) := ∀ x, P.w x ≤ Q.w x
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
structure zb (A : ℝ) (s : ℂ) : Prop where
  xc : 16 ≤ A
  pos : 0 < s.re
  angle : |s.im| ≤ π / (A + 10 * Real.log A) * s.re
def ek (s : ℂ) (y u : ℝ) : ℂ :=
  Complex.exp (-(s * ((y : ℂ) - u)^2 / 2))
def gk (S y u : ℝ) : ℝ := Real.exp (-(S * (y-u)^2 / 2))
def xx (s : ℂ) : ℂ := s * s ^ (1/2 : ℂ) / (√(2*π) : ℝ)
namespace za
structure wa (P : za) (A : ℝ) : Prop where
  total_le : P.total ≤ 2
  floor : ∀ u ∈ P.S, Real.exp (-A) ≤ P.w u
def D (P : za) (s : ℂ) (y : ℝ) : ℂ := ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u
def Dpos (P : za) (S y : ℝ) : ℝ := ∑ u ∈ P.S, P.w u * gk S y u
def N (P : za) (s : ℂ) (y : ℝ) : ℂ := ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * u
def m (P : za) (s : ℂ) (y : ℝ) : ℂ := P.N s y / P.D s y
def R (P : za) (s : ℂ) (y : ℝ) : ℂ :=
  ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * ((u : ℂ) - P.m s y)^2
def B (P : za) (s : ℂ) : ℂ := xx s * ∫ y : ℝ, P.R s y
def xi {ι : Type*} (P : za) (I : Finset ι) (H : ι → za) : Prop :=
  ∀ u, P.w u = ∑ i ∈ I, (H i).w u
def zh (P : za) (d : ℝ) : Prop :=
  ∀ u ∈ P.S, ∀ v ∈ P.S, u ≠ v → d ≤ |u-v|
def vir (P : za) (y u : ℝ) : Prop := u ∈ P.S ∧ ∀ v ∈ P.S, |y-u| ≤ |y-v|
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
lemma wah (s : ℂ) (y u : ℝ) : ‖ek s y u‖ = gk s.re y u := by
  rw [ek, gk, Complex.norm_exp, ← Complex.ofReal_sub, ← Complex.ofReal_pow]
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
lemma wbr (S y u : ℝ) : ek S y u = (gk S y u : ℂ) := by
  simp [ek, gk]
lemma xf (S y u : ℝ) : 0 < gk S y u := Real.exp_pos _
lemma zau (s : ℂ) : ‖xx s‖ = ‖s‖ * √‖s‖ / √(2*π) := by
  rw [xx, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real, Real.sqrt_eq_rpow ‖s‖]
lemma vck (ht : 0 < t) :
    xx (t : ℂ) = ((t * √t / √(2*π) : ℝ) : ℂ) := by
  rw [xx, Complex.ofReal_div, Complex.ofReal_mul, Real.sqrt_eq_rpow t,
    Complex.ofReal_cpow ht.le]
  norm_num
namespace zb
lemma wix (hs : zb A s) : 0 < A := by linarith [hs.xc]
lemma norm_pos (hs : zb A s) : 0 < ‖s‖ :=
  hs.pos.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
lemma norm_le (hs : zb A s) : ‖s‖ ≤ 2*s.re := by
  have hl := Real.log_pos (show 1 < A by linarith [hs.xc])
  have h : π / (A + 10 * Real.log A) ≤ 1 :=
    (div_le_iff₀ (by linarith [hs.xc])).mpr (by linarith [hs.xc, Real.pi_lt_four])
  refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
  rw [abs_of_pos hs.pos, two_mul]
  exact add_le_add_right (hs.angle.trans (mul_le_of_le_one_left hs.pos.le h)) _
lemma vgi (hs : zb A s) : √‖s‖ ≤ 2 * √s.re := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [hs.norm_le, hs.pos, Real.sq_sqrt hs.pos.le]⟩
lemma ofReal (hA : 16 ≤ A) (ht : 0 < t) : zb A (t : ℂ) := by
  refine ⟨hA, ht, ?_⟩
  have hl := Real.log_pos (show 1 < A by linarith)
  simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
  have hp : 0 < A := by linarith
  positivity
end zb
namespace za
lemma weight_nonneg (P : za) (u : ℝ) : 0 ≤ P.w u := by
  by_cases h : u ∈ P.S
  · exact (P.pos u h).le
  · exact (P.off u h).ge
lemma vbu (hu : P.w u ≠ 0) : u ∈ P.S := by
  by_contra h
  exact hu (P.off u h)
lemma xbn (P : za) : 0 < P.total := Finset.sum_pos P.pos P.nonempty
lemma xcn (P : za) (S y : ℝ) : 0 < P.Dpos S y :=
  Finset.sum_pos (fun u hu => mul_pos (P.pos u hu) (xf _ _ _)) P.nonempty
lemma xdc (P : za) (S y : ℝ) : P.D S y = (P.Dpos S y : ℂ) := by
  simp [D, Dpos, wbr]
lemma xbi (P : za) (y : ℝ) : ∃ u, P.vir y u :=
  P.S.exists_min_image (fun u => |y-u|) P.nonempty
namespace xi
lemma xia (hg : P.xi I H) {i : ι} (hi : i ∈ I) (u : ℝ) :
    (H i).w u ≤ P.w u := by
  rw [hg u]
  exact Finset.single_le_sum (fun j _ => (H j).weight_nonneg u) hi
lemma mem (hg : P.xi I H) {i : ι} (hi : i ∈ I) (hu : u ∈ (H i).S) : u ∈ P.S :=
  vbu (((H i).pos u hu).trans_le (hg.xia hi u)).ne'
lemma cover (hg : P.xi I H) (hu : u ∈ P.S) : ∃ i ∈ I, u ∈ (H i).S := by
  have h := (P.pos u hu).ne'
  rw [hg u] at h
  obtain ⟨i, hi, hiu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi, vbu hiu⟩
lemma sum (hg : P.xi I H) (f : ℝ → ℂ) :
    (∑ u ∈ P.S, (P.w u : ℂ) * f u) =
      ∑ i ∈ I, ∑ u ∈ (H i).S, ((H i).w u : ℂ) * f u := by
  unfold xi at hg
  simp_rw [hg, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset
    (fun _ hu => xi.mem hg hi hu) ?_).symm
  intro u _ hu
  simp [(H i).off u hu]
lemma xgi (hg : P.xi I H) (f : ℝ → ℝ) :
    (∑ u ∈ P.S, P.w u * f u) = ∑ i ∈ I, ∑ u ∈ (H i).S, (H i).w u * f u := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hg.sum (fun u => (f u : ℂ))
lemma total (hg : P.xi I H) : P.total = ∑ i ∈ I, (H i).total := by
  simpa [za.total] using hg.xgi (fun _ => 1)
end xi
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
lemma zj (hS : 0 < S) (u : ℝ) : Integrable (fun y => gk S y u) := by
  have h := (integrable_exp_neg_mul_sq (half_pos hS)).comp_sub_right u
  convert h using 1
  funext y
  unfold gk
  congr 1
  ring
lemma vaa (hS : 0 < S) (u : ℝ) : (∫ y : ℝ, gk S y u) = √(2*π) / √S := by
  have h : (fun y => gk S y u) = (fun y => Real.exp (-(S/2)*(y-u)^2)) := by
    funext y
    unfold gk
    congr 1
    ring
  rw [h, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(S/2)*y^2)),
    integral_gaussian, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
namespace za
def zc (P : za) (L : ℝ) (s : ℂ) : Prop :=
  ∀ y : ℝ, P.Dpos s.re y ≤ L * ‖P.D s y‖
lemma zf (P : za) (t : ℝ) : P.zc 1 (t : ℂ) := by
  intro y
  rw [xdc, Complex.norm_real, Real.norm_of_nonneg (P.xcn _ _).le, one_mul,
    Complex.ofReal_re]
lemma wca (P : za) (hS : 0 < S) : Integrable (P.Dpos S) :=
  integrable_finset_sum _ fun u _ => (zj hS u).const_mul (P.w u)
lemma wid (P : za) (hst : S ≤ t) (y : ℝ) : P.Dpos t y ≤ P.Dpos S y := by
  refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (P.pos u hu).le
  apply Real.exp_le_exp.mpr
  gcongr
namespace zc
variable {L : ℝ}
lemma mono (hg : P.zc L s) (hle : L ≤ A) : P.zc A s :=
  fun y => (hg y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
lemma D_ne (hg : P.zc L s) (y : ℝ) : P.D s y ≠ 0 := by
  intro h
  have hD := hg y
  rw [h, norm_zero, mul_zero] at hD
  exact (P.xcn s.re y).not_ge hD
lemma web (hg : P.zc L s) (y : ℝ) :
    (∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * ((u : ℂ) - P.m s y)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change P.N s y - P.D s y * (P.N s y / P.D s y) = 0
  rw [mul_div_cancel₀ _ (hg.D_ne y), sub_self]
lemma cross (hg : P.zc L s) (y : ℝ) (z : ℂ) :
    P.R s y = ∑ u ∈ P.S, (P.w u : ℂ) *
      (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - z)) := by
  calc
    _ = P.R s y + (∑ u ∈ P.S, (P.w u : ℂ) * ek s y u *
        ((u : ℂ) - P.m s y)) * (P.m s y - z) := by rw [hg.web y, zero_mul, add_zero]
    _ = _ := by
      rw [R, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
lemma vae (hg : P.zc L s) (hd : 0 ≤ d)
    (hm : ∀ u ∈ P.S, |u| ≤ d) (y : ℝ) : ‖P.m s y‖ ≤ L * d := by
  rw [m, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hg.D_ne y)),
    mul_right_comm L d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hg y) hd)
  rw [N, Dpos, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro u hu
  rw [norm_mul, norm_mul, wah, Complex.norm_real, Real.norm_of_nonneg (P.pos u hu).le,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm u hu) (mul_nonneg (P.pos u hu).le (xf _ _ _).le)
lemma xfk (hg : P.zc L s) (hd : 0 ≤ d)
    (hm : ∀ u ∈ P.S, |u| ≤ d) (y : ℝ) :
    ‖P.R s y‖ ≤ P.Dpos s.re y * (d + L*d)^2 := by
  rw [R, Dpos, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro u hu
  rw [norm_mul, norm_mul, wah, Complex.norm_real, Real.norm_of_nonneg (P.pos u hu).le,
    norm_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    (mul_nonneg (P.pos u hu).le (xf _ _ _).le)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hg.vae hd hm y))
  simpa using hm u hu
lemma xga (hg : P.zc L s) : Continuous (P.R s) := by
  have h : Continuous (P.m s) :=
    Continuous.div (f := P.N s) (g := P.D s)
      (by unfold N ek; fun_prop) (by unfold D ek; fun_prop) hg.D_ne
  unfold R ek
  fun_prop
lemma ze (hg : P.zc L s) (hp : 0 < s.re) : Integrable (P.R s) := by
  obtain ⟨u, _, hu⟩ := P.S.exists_max_image (fun u => |u|) P.nonempty
  exact ((P.wca hp).mul_const _).mono' hg.xga.aestronglyMeasurable
    (ae_of_all _ (hg.xfk (abs_nonneg u) hu))
end zc
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
private lemma zii (ht : 2*A ≤ t) :
    t * Real.exp (-t) ≤ 2 * Real.exp (-A) := by
  calc
    _ ≤ (2 * Real.exp (t/2)) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t/2)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
private lemma xil (hS : 0 < S) (hA : 0 < A) (x y u : ℝ) :
    gk S y x * (√S * |y-x|) ≤
      gk S y x * (√S * |y-u| + 1 + 2*A) + 2 * Real.exp (-A) * gk S y u := by
  let a := √S * |y-x|
  let b := √S * |y-u|
  let t := (a^2 - b^2) / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have hbound : a ≤ b + 1 + max 0 t := by
    rcases le_total a b with h|h
    · linarith [le_max_left (0 : ℝ) t]
    · have hsq : (a-b)^2 ≤ a^2-b^2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
      have ht : a ≤ b + 1 + t := by unfold t; nlinarith [sq_nonneg (a-b-1)]
      exact ht.trans (by gcongr; exact le_max_right _ _)
  by_cases ht : t ≤ 2*A
  · exact (mul_le_mul_of_nonneg_left
      (hbound.trans (add_le_add_right (max_le (by positivity) ht) _)) (xf S y x).le).trans
      (le_add_of_nonneg_right (by have := xf S y u; positivity))
  have ht' := le_of_not_ge ht
  rw [max_eq_right (by linarith : 0 ≤ t)] at hbound
  have he : gk S y x = gk S y u * Real.exp (-t) := by
    rw [gk, gk, ← Real.exp_add]
    unfold t a b
    rw [mul_pow, mul_pow, Real.sq_sqrt hS.le, sq_abs, sq_abs]
    congr 1
    ring
  calc
    _ ≤ gk S y x * (b + 1 + 2*A + t) :=
      mul_le_mul_of_nonneg_left (by change a ≤ _; linarith) (xf _ _ _).le
    _ = gk S y x * (b + 1 + 2*A) + t * Real.exp (-t) * gk S y u := by rw [he]; ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (zii ht') (xf S y u).le)
namespace za
private lemma wei (hP : P.wa A) (hA : 0 < A) (hS : 0 < S)
    (y : ℝ) (hu : u ∈ P.S) :
    (∑ x ∈ P.S, P.w x * gk S y x * (√S * |y-x|)) ≤
      P.Dpos S y * (√S * |y-u| + 5 + 2*A) := by
  have hu' : Real.exp (-A) * gk S y u ≤ P.Dpos S y :=
    (mul_le_mul_of_nonneg_right (hP.floor u hu) (xf S y u).le).trans
      (Finset.single_le_sum (f := fun x => P.w x * gk S y x)
        (fun x hx => mul_nonneg (P.pos x hx).le (xf S y x).le) hu)
  calc
    _ ≤ ∑ x ∈ P.S, (P.w x * gk S y x * (√S * |y-u| + 1 + 2*A) +
        P.w x * (2 * Real.exp (-A) * gk S y u)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      simpa only [mul_add, mul_assoc] using
        (mul_le_mul_of_nonneg_left (xil hS hA x y u) (P.pos x hx).le)
    _ = P.Dpos S y * (√S * |y-u| + 1 + 2*A) +
        P.total * (2 * Real.exp (-A) * gk S y u) := by
      rw [Finset.sum_add_distrib, Dpos, total, Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_right hP.total_le
        (show 0 ≤ 2 * Real.exp (-A) * gk S y u by have := xf S y u; positivity)
      linarith only [hc, hu']
private lemma wef (hP : P.wa A) (hA : 0 < A) (hp : 0 < s.re)
    (y : ℝ) (hu : u ∈ P.S) :
    √s.re * ‖P.N s y - P.D s y * y‖ ≤ P.Dpos s.re y * (√s.re * |y-u| + 5 + 2*A) := by
  rw [N, D, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  refine le_trans ?_ (wei hP hA hp y hu)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [← mul_sub, norm_mul, norm_mul, wah, Complex.norm_real,
    Real.norm_of_nonneg (P.pos x hx).le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]
  exact le_of_eq (by ring)
private lemma vie (hA : 16 ≤ A) (ht : 0 ≤ t) :
    4*A*(t+5+2*A) ≤ 1000*A^2*(1+t) := by
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ A^2 - A := by nlinarith
  nlinarith [mul_nonneg hb ht, mul_nonneg ha ht]
lemma zc.wcl (hg : P.zc (2*A) s) (hP : P.wa A) (hA : 16 ≤ A)
    (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) (y : ℝ) (hu : u ∈ P.S) :
    √‖s‖ * ‖P.m s y - (y : ℂ)‖ ≤ 1000*A^2*(1 + √s.re * |y-u|) := by
  have hs : √‖s‖ ≤ 2*√s.re := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  rw [m, div_sub' (hg.D_ne y), norm_div, ← mul_div_assoc,
    div_le_iff₀ (norm_pos_iff.mpr (hg.D_ne y))]
  calc
    _ ≤ 2 * √s.re * ‖P.N s y - P.D s y * y‖ :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ 2 * (P.Dpos s.re y * (√s.re * |y-u| + 5 + 2*A)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wef hP (by linarith) hp y hu) (by norm_num)
    _ ≤ 2 * (2*A * ‖P.D s y‖ * (√s.re * |y-u| + 5 + 2*A)) := by
      have ha : 0 < A := by linarith
      gcongr
      exact hg y
    _ = 4*A*(√s.re * |y-u| + 5 + 2*A) * ‖P.D s y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (vie hA (by positivity)) (norm_nonneg _)
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
namespace Angular
private lemma xdx (hA : 16 ≤ A)
    (hz : |x| ≤ π / (A + 9 * Real.log A) * ((A + 5 * Real.log A)/2)) :
    1 ≤ A * Real.cos x := by
  have h : 0 < A := by linarith
  have hl : 1 ≤ Real.log A :=
    (Real.le_log_iff_exp_le h).mpr (by linarith [Real.exp_one_lt_three])
  have hl' : 0 < Real.log A := by linarith
  have hgap : A * (A + 5 * Real.log A) ≤ (A-1) * (A + 9 * Real.log A) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hl)]
  have hz' : |x| ≤ π/2 - π/(2*A) := by
    refine hz.trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hgap Real.pi_pos.le]
  have hpi : 0 < π/(2*A) := by positivity
  have ha := Real.mul_le_sin (show 0 ≤ π/2 - |x| by linarith)
    (show π/2 - |x| ≤ π/2 by linarith [abs_nonneg x])
  rw [Real.sin_pi_div_two_sub, Real.cos_abs] at ha
  calc
    (1 : ℝ) = A * (2 / π * (π / (2*A))) := by field_simp
    _ ≤ A * (2 / π * (π/2 - |x|)) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left ha h.le
private lemma whb (hP : P.wa A) (hA : 16 ≤ A) :
    (A+1) * Real.exp (-(A + 5 * Real.log A)) * P.total ≤ Real.exp (-A) / 2 := by
  have h : 0 < A := by linarith
  have he : -(A + 5 * Real.log A) = -A - (↑(5 : ℕ) : ℝ) * Real.log A := by norm_num; ring
  have ht : (A+1) * P.total / A^5 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := pow_le_pow_right₀ (show 1 ≤ A by linarith) (by decide : 2 ≤ 5)
    nlinarith [mul_le_mul_of_nonneg_left hP.total_le (show 0 ≤ A+1 by linarith)]
  rw [he, Real.exp_sub, Real.exp_nat_mul, Real.exp_log h]
  calc
    _ = Real.exp (-A) * ((A+1)*P.total/A^5) := by ring
    _ ≤ Real.exp (-A) * (1/2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = _ := by ring
private lemma wfo (s : ℂ) (θ y x : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * ek s y x).re =
      gk s.re y x * Real.cos (θ - s.im*(y-x)^2/2) := by
  rw [ek, ← Complex.exp_add, Complex.exp_re, ← Complex.ofReal_sub, ← Complex.ofReal_pow]
  simp only [gk, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, neg_zero,
    mul_one, add_zero, zero_add, sub_eq_add_neg]
private def axis (A : ℝ) (s : ℂ) (y u : ℝ) :=
  s.im*(y-u)^2/2 + s.im/s.re * ((A+5*Real.log A)/2)
private lemma xgu (hA : 16 ≤ A) (hp : 0 < s.re)
    (hang : |s.im| ≤ π / (A + 9 * Real.log A) * s.re) (hnear : |y-u| ≤ |y-x|) :
    gk s.re y x ≤ A * (Complex.exp ((axis A s y u : ℂ) * Complex.I) * ek s y x).re +
      (A+1) * Real.exp (-(A + 5*Real.log A)) * gk s.re y u := by
  rw [wfo]
  let t := s.re*(y-x)^2/2 - s.re*(y-u)^2/2
  let L := A + 5 * Real.log A
  have ha : 0 < A := by linarith
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  have ht : 0 ≤ t := by
    have hsq : (y-u)^2 ≤ (y-x)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnear 2
    exact sub_nonneg.mpr (by gcongr)
  have hg := xf s.re y x
  have hu := xf s.re y u
  rcases le_total t L with h|h
  · have he : axis A s y u - s.im*(y-x)^2/2 = s.im/s.re * (L/2 - t) := by
      unfold axis L t
      field_simp
      ring
    rw [he]
    have hphase : |s.im / s.re * (L/2-t)| ≤ π / (A + 9*Real.log A) * (L/2) := by
      rw [abs_mul, abs_div, abs_of_pos hp]
      exact mul_le_mul ((div_le_iff₀ hp).mpr hang) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _) (by positivity)
    have hc := xdx hA hphase
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_left_comm]
    exact le_mul_of_one_le_right hg.le hc
  · have hfar : gk s.re y x ≤ Real.exp (-L) * gk s.re y u := by
      rw [gk, gk, ← Real.exp_add, Real.exp_le_exp]
      unfold t at h
      linarith
    have hc : -(gk s.re y x) ≤ gk s.re y x * Real.cos (axis A s y u - s.im*(y-x)^2/2) := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.neg_one_le_cos (axis A s y u - s.im*(y-x)^2/2)) hg.le
    rw [mul_assoc (A+1)]
    exact le_trans (by linarith :
      gk s.re y x ≤ A * (-gk s.re y x) + (A+1) * gk s.re y x)
      (add_le_add (mul_le_mul_of_nonneg_left hc ha.le)
        (mul_le_mul_of_nonneg_left hfar (by positivity)))
private lemma guard (hP : P.wa A) (hA : 16 ≤ A) (hp : 0 < s.re)
    (hang : |s.im| ≤ π / (A + 9*Real.log A) * s.re) :
    P.zc (2*A) s := by
  intro y
  obtain ⟨u, hu, hn⟩ := P.xbi y
  have ha : 0 < A := by linarith
  have hu' : Real.exp (-A) * gk s.re y u ≤ P.Dpos s.re y :=
    (mul_le_mul_of_nonneg_right (hP.floor u hu) (xf _ _ _).le).trans
      (Finset.single_le_sum (f := fun x => P.w x * gk s.re y x)
        (fun x hx => mul_nonneg (P.pos x hx).le (xf _ _ _).le) hu)
  let r := Complex.exp ((axis A s y u : ℂ) * Complex.I)
  let C := (A+1) * Real.exp (-(A + 5*Real.log A))
  have hproj : P.Dpos s.re y ≤ A*‖P.D s y‖ + P.Dpos s.re y/2 := by
    calc
      _ ≤ ∑ x ∈ P.S, (A * (r * ((P.w x : ℂ) * ek s y x)).re +
          C * P.w x * gk s.re y u) := by
        apply Finset.sum_le_sum
        intro x hx
        have h := mul_le_mul_of_nonneg_left (xgu hA hp hang (hn x hx))
          (P.pos x hx).le
        rw [mul_left_comm r, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine h.trans_eq ?_
        unfold r C
        ring
      _ = A * (r * P.D s y).re + C * P.total * gk s.re y u := by
        rw [Finset.sum_add_distrib, za.D, za.total, Finset.mul_sum,
          Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        apply add_le_add
        · refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq ?_) ha.le
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        · refine (mul_le_mul_of_nonneg_right (whb hP hA) (xf _ _ _).le).trans ?_
          linarith only [hu']
  linarith only [hproj]
end Angular
namespace za.wa
lemma wae (hP : P.wa A) (hs : zb A s) :
    ∀ᶠ z in 𝓝 s, P.zc (2*A) z := by
  have ha := hs.wix
  have hl : 0 < Real.log A := Real.log_pos (by linarith [hs.xc])
  have hang : |s.im| < π / (A + 9*Real.log A) * s.re :=
    hs.angle.trans_lt (mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)) hs.pos)
  have he : ∀ᶠ z in 𝓝 s, |z.im| < π / (A + 9*Real.log A) * z.re :=
    ContinuousAt.eventually_lt (f := fun z : ℂ => |z.im|)
      (g := fun z => π / (A + 9*Real.log A) * z.re) (by fun_prop) (by fun_prop) hang
  filter_upwards [he, Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.pos)]
    with z hz hp
  exact Angular.guard hP hs.xc hp hz.le
lemma zv (hP : P.wa A) (hs : zb A s) : P.zc (2*A) s :=
  (hP.wae hs).self_of_nhds
lemma ze (hP : P.wa A) (hs : zb A s) : Integrable (P.R s) :=
  (hP.zv hs).ze hs.pos
lemma cross (hP : P.wa A) (hs : zb A s) (y : ℝ) (z : ℂ) :
    P.R s y = ∑ u ∈ P.S, (P.w u : ℂ) *
      (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - z)) :=
  (hP.zv hs).cross y z
lemma wcl (hP : P.wa A) (hs : zb A s) (y : ℝ) (hu : u ∈ P.S) :
    √‖s‖ * ‖P.m s y - (y : ℂ)‖ ≤ 1000*A^2*(1 + √s.re * |y-u|) :=
  (hP.zv hs).wcl hP hs.xc hs.pos hs.norm_le y hu
end za.wa
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
namespace za
private lemma xbk (ht : 0 < t) (x y : ℝ) :
    gk t y x = √(2*π) * K t x (√t*y) := by
  rw [K_eq, mul_inv_cancel_left₀ (by positivity), ← mul_sub, mul_pow,
    Real.sq_sqrt ht.le, gk]
  congr 1
  ring
private lemma zcu (P : za) (ht : 0 < t) (x y : ℝ) :
    (P.w x : ℂ) * ek t y x = ((√(2*π) * wt P.w t (√t*y) x : ℝ) : ℂ) := by
  rw [wbr, xbk ht, wt, mul_left_comm, ← Complex.ofReal_mul]
lemma ziu (P : za) (ht : 0 < t) (y : ℝ) :
    P.m t y = (center P.S (wt P.w t (√t*y)) : ℂ) := by
  have hd : (↑(√(2*π)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [m, N, D, zcu P ht, center, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hd
lemma ziv (P : za) (ht : 0 < t) (y : ℝ) :
    P.R t y = ((√(2*π) * vn P.S P.w t (√t*y) : ℝ) : ℂ) := by
  simp only [R, zcu P ht, ziu P ht, vn, energy, xv,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_pow,
    Finset.mul_sum, mul_assoc]
theorem wgd (P : za) (ht : 0 < t) :
    P.B (t : ℂ) = ((t * P.value t : ℝ) : ℂ) := by
  have h : (∫ y : ℝ, P.R t y) =
      ((√(2*π) * ((√t)⁻¹ * P.value t) : ℝ) : ℂ) := by
    simp_rw [P.ziv ht]
    erw [integral_complex_ofReal, integral_const_mul,
      Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul]
    rfl
  rw [B, h, vck ht, ← Complex.ofReal_mul]
  congr 1
  field_simp
lemma vem (P : za) (x : ℝ) : P.B (Complex.exp x) = (P.xb x : ℂ) := by
  rw [← Complex.ofReal_exp]
  exact P.wgd (Real.exp_pos x)
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
namespace ProfileBound
def cost (A : ℝ) (s : ℂ) (d : ℝ) : ℝ :=
  5*10^9 * A^4 * Real.exp (-‖s‖ * d^2 / 128)
def scale (A : ℝ) (s : ℂ) (y u : ℝ) : ℝ := 1000*A^2*(1 + √s.re * |y-u|)
lemma wbk (A : ℝ) (s : ℂ) (d : ℝ) : 0 ≤ cost A s d := by
  unfold cost
  positivity
lemma wgg (A : ℝ) (s : ℂ) (y u : ℝ) : 0 ≤ scale A s y u := by
  unfold scale
  positivity
lemma site (hs : zb A s) (h : |y-v| ≤ |y-u|) :
    √‖s‖ * ‖(v : ℂ) - y‖ ≤ scale A s y u := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc
    _ ≤ 2*√s.re * |y-u| :=
      mul_le_mul hs.vgi h (abs_nonneg _) (by positivity)
    _ ≤ scale A s y u := by
      rw [scale, mul_assoc, mul_add, mul_one]
      have ha : 2 ≤ 1000*A^2 := by nlinarith [hs.xc]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right ha (by positivity))
lemma mean (hP : P.wa A) (hs : zb A s) (hv : v ∈ P.S)
    (h : |y-v| ≤ |y-u|) : √‖s‖ * ‖P.m s y - y‖ ≤ scale A s y u := by
  refine (hP.wcl hs y hv).trans ?_
  unfold scale
  gcongr
lemma gap {a b : ℂ}
    (ha : √‖s‖ * ‖a - y‖ ≤ scale A s y u)
    (hb : √‖s‖ * ‖b - y‖ ≤ scale A s y u) :
    √‖s‖ * ‖a - b‖ ≤ 2 * scale A s y u := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub a y b)
    (Real.sqrt_nonneg _)).trans ?_
  rw [norm_sub_rev (y : ℂ) b, mul_add, two_mul]
  exact add_le_add ha hb
lemma far (h : |y-v| ≤ |y-u|) (hsep : d ≤ |u-v|) : d ≤ 2 * |y-u| := by
  have hh := abs_sub_le u y v
  rw [abs_sub_comm u y] at hh
  linarith
private lemma gaussian (hs : zb A s) (hd : 0 ≤ d) (hfar : d ≤ 2 * |y-u|) :
    gk s.re y u * (1 + √s.re * |y-u|)^2 ≤
      16 * Real.exp (-‖s‖ * d^2 / 128) * gk (s.re/2) y u := by
  have ht : ‖s‖ * d^2 ≤ 8 * s.re * (y-u)^2 := by
    calc
      _ ≤ (2*s.re) * (2*|y-u|)^2 :=
        mul_le_mul hs.norm_le (pow_le_pow_left₀ hd hfar 2) (sq_nonneg _) (by linarith [hs.pos])
      _ = _ := by rw [mul_pow, sq_abs]; ring
  let r := √s.re * |y-u|
  have hr : r^2 = s.re * (y-u)^2 := by
    unfold r
    rw [mul_pow, Real.sq_sqrt hs.pos.le, sq_abs]
  have hb : (1+r)^2 ≤ 16 * Real.exp (r^2/8) := by
    nlinarith [sq_nonneg (r-1), Real.add_one_le_exp (r^2/8)]
  refine (mul_le_mul_of_nonneg_left hb (xf _ _ _).le).trans ?_
  rw [gk, gk, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith [sq_nonneg r]
lemma term (hs : zb A s) (hd : 0 ≤ d) {a b : ℂ}
    (ha : √‖s‖ * ‖a‖ ≤ 2 * scale A s y u)
    (hb : √‖s‖ * ‖b‖ ≤ 2 * scale A s y u)
    (hfar : d ≤ 2 * |y-u| ∨ b = 0) (w : ℝ) :
    ‖s‖ * ‖(w : ℂ) * (ek s y u * a * b)‖ ≤
      cost A s d * (|w| * gk (s.re/2) y u) := by
  rcases hfar with hfar|rfl
  · rw [norm_mul, norm_mul, norm_mul, wah, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = |w| * gk s.re y u * ((√‖s‖ * ‖a‖) * (√‖s‖ * ‖b‖)) := by
        calc
          _ = |w| * gk s.re y u * (‖s‖ * (‖a‖ * ‖b‖)) := by ring
          _ = _ := by
            conv_lhs => rw [← Real.mul_self_sqrt (norm_nonneg s)]
            ring
      _ ≤ |w| * gk s.re y u * ((2 * scale A s y u) * (2 * scale A s y u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul ha hb (by positivity) (by have := wgg A s y u; positivity))
          (by have := xf s.re y u; positivity)
      _ = (4000000*A^4 * |w|) * (gk s.re y u * (1 + √s.re * |y-u|)^2) := by
        unfold scale
        ring
      _ ≤ (4000000*A^4 * |w|) *
          (16 * Real.exp (-‖s‖ * d^2 / 128) * gk (s.re/2) y u) :=
        mul_le_mul_of_nonneg_left (gaussian hs hd hfar) (by positivity)
      _ = 64000000 * A^4 * Real.exp (-‖s‖ * d^2 / 128) *
          (|w| * gk (s.re/2) y u) := by ring
      _ ≤ _ := by
        have := xf (s.re/2) y u
        unfold cost
        gcongr
        norm_num
  · simp only [mul_zero, norm_zero]
    exact mul_nonneg (wbk _ _ _) (mul_nonneg (abs_nonneg _) (xf _ _ _).le)
lemma integrate {F : ℝ → ℂ} {T : Finset ℝ} {w : ℝ → ℝ} (hs : zb A s)
    (hF : Integrable F) (hw : ∀ u ∈ T, 0 ≤ w u)
    (h : ∀ y, ‖s‖ * ‖F y‖ ≤ cost A s d * ∑ u ∈ T, w u * gk (s.re/2) y u) :
    ‖xx s * ∫ y, F y‖ ≤
      10^10 * A^4 * Real.exp (-‖s‖ * d^2/128) * ∑ u ∈ T, w u := by
  have hp := half_pos hs.pos
  have hi : ∀ u ∈ T, Integrable (fun y => w u * gk (s.re/2) y u) :=
    fun u _ => (zj hp u).const_mul _
  have hmain : ‖s‖ * ‖∫ y, F y‖ ≤
      cost A s d * ((∑ u ∈ T, w u) * (√(2*π) / √(s.re/2))) := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (norm_nonneg s)).trans ?_
    rw [← integral_const_mul]
    refine (integral_mono (hF.norm.const_mul ‖s‖)
      ((integrable_finset_sum T hi).const_mul _) h).trans_eq ?_
    rw [integral_const_mul, integral_finset_sum T hi]
    simp_rw [integral_const_mul, vaa hp, Finset.sum_mul]
  have hrt : √‖s‖ / √(s.re/2) ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le, hs.norm_le]⟩
  rw [norm_mul, zau]
  calc
    _ = (√‖s‖ / √(2*π)) * (‖s‖ * ‖∫ y, F y‖) := by ring
    _ ≤ (√‖s‖ / √(2*π)) *
        (cost A s d * ((∑ u ∈ T, w u) * (√(2*π) / √(s.re/2)))) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (√‖s‖ / √(s.re/2)) * (cost A s d * ∑ u ∈ T, w u) := by
      field_simp
    _ ≤ 2 * (cost A s d * ∑ u ∈ T, w u) :=
      mul_le_mul_of_nonneg_right hrt (mul_nonneg (wbk _ _ _) (Finset.sum_nonneg hw))
    _ = _ := by unfold cost; ring
end ProfileBound
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
namespace za.wa
open ProfileBound
theorem waj (hP : P.wa A) (hs : zb A s) (hd : 0 ≤ d)
    (hsep : P.zh d) :
    ‖P.B s‖ ≤ 10^10 * A^4 * Real.exp (-‖s‖ * d^2/128) * P.total := by
  apply integrate hs (hP.ze hs) (fun u hu => (P.pos u hu).le)
  intro y
  obtain ⟨v, hv, hn⟩ := P.xbi y
  rw [hP.cross hs y v]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' := site (u := u) (y := y) hs le_rfl
  have hv' := site hs (hn u hu)
  have hm := mean hP hs (y := y) hu le_rfl
  have he : d ≤ 2*|y-u| ∨ (u : ℂ) - v = 0 := by
    by_cases e : u = v
    · exact Or.inr (by rw [e, sub_self])
    · exact Or.inl (ProfileBound.far (hn u hu) (hsep u hu v hv e))
  simpa only [abs_of_pos (P.pos u hu)] using term hs hd (gap hu' hm) (gap hu' hv') he (P.w u)
private lemma wdv (hP : P.wa A) (hQ : Q.wa A)
    (hs : zb A s) (he : P.S = Q.S) (y : ℝ) :
    P.R s y - Q.R s y =
      ∑ u ∈ P.S, ((P.w u - Q.w u : ℝ) : ℂ) *
        (ek s y u * ((u : ℂ) - P.m s y) * ((u : ℂ) - Q.m s y)) := by
  rw [hP.cross hs y (Q.m s y), hQ.cross hs y (P.m s y), ← he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_sub]; ring
theorem wiu (hP : P.wa A) (hQ : Q.wa A)
    (hs : zb A s) (he : P.S = Q.S) :
    ‖P.B s - Q.B s‖ ≤ 10^10 * A^4 * ∑ u ∈ P.S ∪ Q.S, |P.w u - Q.w u| := by
  rw [B, B, ← mul_sub, ← integral_sub (hP.ze hs) (hQ.ze hs), ← he,
    Finset.union_idempotent]
  have hh : ∀ y, ‖s‖ * ‖P.R s y - Q.R s y‖ ≤
      ProfileBound.cost A s 0 * ∑ u ∈ P.S, |P.w u - Q.w u| * gk (s.re/2) y u := by
    intro y
    rw [wdv hP hQ hs he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' := site (u := u) (y := y) hs le_rfl
    exact term hs (le_refl 0) (gap hu' (mean hP hs hu le_rfl))
      (gap hu' (mean hQ hs (he ▸ hu) le_rfl)) (.inl (by positivity)) _
  simpa using integrate (F := fun y => P.R s y - Q.R s y) hs
    ((hP.ze hs).sub (hQ.ze hs)) (fun _ _ => abs_nonneg _) hh
private lemma vz (hP : P.wa A) (hs : zb A s) (hg : P.xi I H)
    (hH : ∀ i ∈ I, (H i).wa A) (y : ℝ) (z : ℂ) :
    P.R s y - ∑ i ∈ I, (H i).R s y =
      ∑ i ∈ I, ∑ u ∈ (H i).S, ((H i).w u : ℂ) *
        (ek s y u * ((u : ℂ) - P.m s y) * ((H i).m s y - z)) := by
  rw [hP.cross hs y z, hg.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hH i hi).cross hs y (P.m s y), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem wgc (hP : P.wa A) (hs : zb A s) (hg : P.xi I H)
    (hH : ∀ i ∈ I, (H i).wa A) (hd : 0 ≤ d)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∀ u ∈ (H i).S, ∀ v ∈ (H j).S, d ≤ |u-v|) :
    ‖P.B s - ∑ i ∈ I, (H i).B s‖ ≤
      10^10 * A^4 * Real.exp (-‖s‖*d^2/128) * P.total := by
  have hi : ∀ i ∈ I, Integrable ((H i).R s) := fun i hi => (hH i hi).ze hs
  simp only [B, ← Finset.mul_sum]
  rw [← mul_sub, ← integral_finset_sum I hi,
    ← integral_sub (hP.ze hs) (integrable_finset_sum I hi)]
  apply integrate hs ((hP.ze hs).sub (integrable_finset_sum I hi))
    (fun u hu => (P.pos u hu).le)
  intro y
  obtain ⟨v, hv, hn⟩ := P.xbi y
  obtain ⟨j, hj, hvj⟩ := hg.cover hv
  rw [Pi.sub_apply, vz hP hs hg hH y ((H j).m s y), hg.xgi]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hI => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg s)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hm := hg.mem hI hu
  have he : d ≤ 2 * |y-u| ∨ (H i).m s y - (H j).m s y = 0 := by
    by_cases e : i = j
    · exact Or.inr (by rw [e, sub_self])
    · exact Or.inl (ProfileBound.far (hn u hm) (hsep i hI j hj e u hu v hvj))
  have hu' := site (u := u) (y := y) hs le_rfl
  simpa only [abs_of_pos ((H i).pos u hu)] using term hs hd
    (gap hu' (mean hP hs hm le_rfl))
    (gap (mean (hH i hI) hs hu le_rfl) (mean (hH j hj) hs hvj (hn u hm))) he ((H i).w u)
end za.wa
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Metric
theorem wz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {s : ℂ} {M : α → ℝ} (hM : Integrable M μ)
    (hmeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (h : ∀ᶠ z in 𝓝 s, ∀ y, DifferentiableAt ℂ (fun u => F u y) z ∧ ‖F z y‖ ≤ M y) :
    AnalyticAt ℂ (fun z => ∫ y, F z y ∂μ) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_nhds] with v hv
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.mem_iff.mp hv
  have hall : ∀ z ∈ closedBall v r, ∀ y,
      DifferentiableAt ℂ (fun u => F u y) z ∧ ‖F z y‖ ≤ M y := fun _ hz => hh hz
  have hmid := mem_closedBall_self (x := v) hr.le
  let D := fun z y => deriv (fun u => F u y) z
  have hdm : AEStronglyMeasurable (D v) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] v)
      (f := fun z y => slope (fun u => F u y) v z) ?_ ?_
    · intro z
      simp only [slope_def_field, div_eq_mul_inv]
      exact ((hmeas z).sub (hmeas v)).mul aestronglyMeasurable_const
    · exact ae_of_all _ fun y => hasDerivAt_iff_tendsto_slope.mp (hall v hmid y).1.hasDerivAt
  have hbound : ∀ y, ∀ z ∈ closedBall v (r/2), ‖D z y‖ ≤ M y / (r/2) := by
    intro y z hz
    have hsub : closedBall z (r/2) ⊆ closedBall v r := by
      apply closedBall_subset_closedBall'
      rw [mem_closedBall] at hz
      linarith
    have hd : DifferentiableOn ℂ (fun u => F u y) (closedBall v r) :=
      fun u hu => (hall u hu y).1.differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
      (fun u hu => (hall u (hsub (sphere_subset_closedBall hu)) y).2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (closedBall_mem_nhds v (half_pos hr)) (Eventually.of_forall hmeas)
    (hM.mono' (hmeas v) (ae_of_all _ fun y => (hall v hmid y).2))
    hdm (ae_of_all _ hbound) (hM.div_const (r/2))
    (ae_of_all _ fun y u hu =>
      (hall u (closedBall_subset_closedBall (half_le_self hr.le) hu) y).1.hasDerivAt)).2.differentiableAt
variable {P Q : za} {A B S d x y u v t : ℝ} {s : ℂ} {ι : Type*} {I : Finset ι} {H : ι → za}
lemma xbo (hs : 0 < s.re) (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => z ^ c) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  exact differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
lemma vdi (hs : 0 < s.re) : AnalyticAt ℂ xx s :=
  (analyticAt_id.mul (xbo hs (1/2))).div_const
namespace za
lemma xdw (hd : P.D s y ≠ 0) :
    DifferentiableAt ℂ (fun z => P.R z y) s := by
  have hm : DifferentiableAt ℂ (fun z => P.m z y) s :=
    DifferentiableAt.div (c := fun z => P.N z y) (d := fun z => P.D z y)
      (by unfold N ek; fun_prop) (by unfold D ek; fun_prop) hd
  unfold R ek
  fun_prop
lemma zgr (P : za) (s : ℂ) : Measurable (P.R s) := by
  unfold R m D N ek
  fun_prop
theorem vah {L : ℝ} (hp : 0 < s.re)
    (hg : ∀ᶠ z in 𝓝 s, P.zc L z) : AnalyticAt ℂ P.B s := by
  obtain ⟨u, _, hu⟩ := P.S.exists_max_image (fun u => |u|) P.nonempty
  refine (vdi hp).mul (wz (F := P.R)
    ((P.wca (half_pos hp)).mul_const ((|u| + L*|u|)^2))
    (fun z => (P.zgr z).aestronglyMeasurable) ?_)
  filter_upwards [hg, Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hp))] with z hz hz'
  intro y
  refine ⟨xdw (hz.D_ne y), (hz.xfk (abs_nonneg u) hu y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (P.wid hz'.le y) (sq_nonneg _)
theorem wa.vg (hP : P.wa A) (hs : zb A s) :
    AnalyticAt ℂ P.B s := vah hs.pos (hP.wae hs)
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse.za
def variation (P Q : za) : ℝ := ∑ u ∈ P.S ∪ Q.S, |P.w u - Q.w u|
structure we (P Q : za) (a d : ℝ) (n : ℕ) : Prop where
  left : ∀ u ∈ P.S, |u-a| ≤ d
  right : ∀ u ∈ Q.S, |u-a| ≤ d
  vba : ∀ k < n, P.moment k = Q.moment k
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
structure wk (m : ℕ) (L : ℝ) (P Q : za) : Prop where
  equal : P.total = Q.total
  lower : 1 ≤ P.total
  left : P.wa (5*L)
  right : Q.wa (5*L)
  xhy : P.zh (Real.exp (-L/3000))
  zic : Q.zh (Real.exp (-L/3000))
  matched : P.we Q 0 (Real.exp (L/3000)) m
structure zbt (m : ℕ) (d L : ℝ) (A B : za) : Prop where
  zin : A.total = 1
  xix : B.total = 1
  left : A.wa (1000*L)
  right : B.wa (1000*L)
  vhs : A.zh 1
  ziw : B.zh 1
  matched : A.we B 0 d m
structure Batch (m : ℕ) (d L : ℝ) {n : ℕ} (A B : Fin n → za)
    (w y : Fin n → ℝ) : Prop where
  card : (n:ℝ) ≤ Real.exp (L/100)
  wck : ∑ i, |w i| ≤ Real.exp (-9*L/10)
  floor : ∀ i, Real.exp (-2000*L) ≤ |w i|
  shift : ∀ i, |y i| ≤ L/10
  wdf : ∀ i, zbt m d L (A i) (B i)
def wai {n : ℕ} (A B : Fin n → za) (w y : Fin n → ℝ) (x : ℝ) :=
  ∑ i, w i * ((A i).xb (x-y i) - (B i).xb (x-y i))
def wcf (small : (ℝ → ℝ) → ℝ → Prop) (m : ℕ) (d : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk m L P Q →
    small (P.xb - Q.xb) (Real.exp (-L)) →
    ∃ (n : ℕ) (A B : Fin n → za) (w y : Fin n → ℝ), Batch m d L A B w y ∧
      small (P.xb - Q.xb + wai A B w y) (Real.exp (-1500*L))
def Inversion (small : (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ (P Q : za) (b : ℝ), small (P.xb - Q.xb) b →
    ∀ x, |P.xb x - Q.xb x| ≤ K*b
def xal (small : (ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∀ᶠ A : ℝ in atTop, ∀ (F : ℂ → ℂ) (f : ℝ → ℝ) (b : ℝ), 0 ≤ b →
    (∀ s, zb A s → AnalyticAt ℂ F s) →
    (∀ x : ℝ, F ↑(Real.exp x) = ↑(f x)) →
    (∀ s, zb A s → ‖F s‖ ≤ b * min ‖s‖ ‖s‖⁻¹) →
    small f (b * Real.exp (3*A))
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
def spec (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ω * x) * (f x : ℂ)
def cost (ω : ℝ) := Real.exp (2 * √(π * |ω|))
structure Small (f : ℝ → ℝ) (b : ℝ) : Prop where
  cont : Continuous f
  int : Integrable f
  bound : ∀ ω, cost ω * ‖spec f ω‖ ≤ b
variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}
lemma xm (ω : ℝ) : 0 < cost ω := Real.exp_pos _
lemma wec (hf : Integrable f) (ω : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-Complex.I * ω * x) * (f x : ℂ)) := by
  apply Integrable.mono' hf.norm
  · exact (show Continuous (fun x : ℝ => Complex.exp (-Complex.I * ω * x)) by
      fun_prop).aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable
  filter_upwards with x
  simp [Complex.norm_exp,Real.norm_eq_abs]
lemma zge (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    spec (f+g) ω = spec f ω + spec g ω := by
  simp only [spec,Pi.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (wec hf ω) (wec hg ω)
theorem Small.add (hf : Small f a) (hg : Small g b) : Small (f+g) (a+b) := by
  refine ⟨hf.cont.add hg.cont,hf.int.add hg.int,fun ω => ?_⟩
  rw [zge hf.int hg.int]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (xm ω).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf.bound ω) (hg.bound ω)
theorem Small.mono (hf : Small f a) (h : a ≤ b) : Small f b :=
  ⟨hf.cont, hf.int,fun ω => (hf.bound ω).trans h⟩
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
def tiny (P : za) (N : ℝ) := 2 * P.w 1 * Real.exp (-N)
structure Pattern (m : ℕ) (d : ℝ) where
  base : za
  v : ℝ → ℝ
  left : ℝ → za
  right : ℝ → za
  radius : 1 ≤ d
  unit : base.total = 1
  wek : base.zh 1
  pos : (1:ℝ) ∈ base.S
  neg : (-1:ℝ) ∈ base.S
  pair : base.w (-1) = base.w 1
  wew : ∀ u ∈ base.S, u = 1 ∨ u = -1 ∨ 2 ≤ |u|
  bound : ∀ u ∈ base.S, |u| ≤ d
  change : ∀ᶠ N : ℝ in atTop,
    (left N).S = insert 0 base.S ∧ (right N).S = base.S ∧
    (∀ u, (left N).w u = base.w u + if u = 0 then tiny base N else 0) ∧
    (∀ u, (right N).w u = base.w u + tiny base N * v u) ∧
    (left N).total = 1 + tiny base N ∧ (right N).total = 1 + tiny base N ∧
    (left N).we (right N) 0 d m
namespace Pattern
variable {m : ℕ} {d : ℝ}
def diff (p : Pattern m d) (N x : ℝ) :=
  (p.left N).xb x - (p.right N).xb x
def vb (p : Pattern m d) (N : ℝ) (s : ℂ) :=
  (p.left N).B s - (p.right N).B s
def score (p : Pattern m d) (N : ℝ) (ζ : ℂ) :=
  ∫ x : ℝ, Complex.exp (-Complex.I * ζ * x) * (p.diff N x : ℂ)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
variable {m : ℕ} {d K N A : ℝ} (p : Pattern m d)
lemma one_le (u : ℝ) (hu : u ∈ p.base.S) : 1 ≤ |u| := by
  rcases p.wew u hu with rfl|rfl|h
  · simp
  · simp
  · exact le_trans (by norm_num) h
lemma wia : ∀ u ∈ insert 0 p.base.S, ∀ v ∈ insert 0 p.base.S, u ≠ v → 1 ≤ |u-v| := by
  intro u hu v hv hn
  rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
  · exact False.elim (hn rfl)
  · simpa using p.one_le v hv
  · simpa using p.one_le u hu
  · exact p.wek u hu v hv hn
lemma xd (N : ℝ) : 0 < tiny p.base N :=
  mul_pos (mul_pos (by norm_num) (p.base.pos 1 p.pos)) (Real.exp_pos _)
lemma zfh : Tendsto (tiny p.base) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * p.base.w 1))
  rw [mul_zero] at h; exact h
def zan := (2 * p.base.w 1) * (∑ u ∈ insert 0 p.base.S, (1 + |p.v u|))
lemma vdw :
    ∀ᶠ N : ℝ in atTop,
    (p.left N).variation (p.right N) ≤ p.zan * Real.exp (-N) ∧
    (p.right N).variation p.base ≤ p.zan * Real.exp (-N) := by
  filter_upwards [p.change] with N h
  obtain ⟨hl,hr,hw,hv,_⟩ := h
  have H : p.zan * Real.exp (-N) =
      ∑ u ∈ insert 0 p.base.S, tiny p.base N * (1+|p.v u|) := by
    rw [zan,← Finset.mul_sum,tiny]
    ring
  have hs : p.base.S ⊆ insert 0 p.base.S := Finset.subset_insert _ _
  rw [za.variation,za.variation,hl,hr,Finset.union_eq_left.mpr hs,Finset.union_idempotent,H]
  have ht := p.xd N
  constructor
  · refine Finset.sum_le_sum fun u _ => ?_
    have hu : |if u = 0 then tiny p.base N else 0| ≤ tiny p.base N := by
      split <;> simp [abs_of_pos ht,ht.le]
    rw [hw,hv,add_sub_add_left_eq_sub,mul_add,mul_one]
    refine (abs_sub _ _).trans (add_le_add hu ?_)
    rw [abs_mul,abs_of_pos ht]
  · refine (Finset.sum_le_sum_of_subset_of_nonneg hs
      (f:=fun u => |(p.right N).w u - p.base.w u|) (fun _ _ _ => abs_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun u _ => ?_
    rw [hv,add_sub_cancel_left,abs_mul,abs_of_pos ht]
    gcongr
    linarith
theorem regular : ∃ C : ℝ, 16 ≤ C ∧ p.base.wa C ∧
    ∀ᶠ N : ℝ in atTop, (p.left N).wa (N+C) ∧ (p.right N).wa C ∧
      (p.left N).zh 1 ∧ (p.right N).zh 1 ∧
      (p.left N).variation (p.right N) ≤ C * Real.exp (-N) ∧
      (p.right N).variation p.base ≤ C * Real.exp (-N) := by
  have ha : ∀ᶠ C : ℝ in atTop, ∀ u ∈ p.base.S, Real.exp (-C) < p.base.w u := by
    exact p.base.S.eventually_all.mpr fun u hu =>
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (p.base.pos u hu))
  obtain ⟨C,hC,hD,hmin⟩ := ((eventually_ge_atTop (16:ℝ)).and
    ((eventually_ge_atTop p.zan).and ha)).exists
  have hw : ∀ᶠ N : ℝ in atTop, ∀ u ∈ p.base.S, Real.exp (-C) ≤
      p.base.w u + tiny p.base N * p.v u := by
    refine p.base.S.eventually_all.mpr fun u hu => ?_
    have ht := (p.zfh.mul_const (p.v u)).const_add (p.base.w u)
    rw [zero_mul,add_zero] at ht
    exact ht.eventually (le_mem_nhds (hmin u hu))
  refine ⟨C,hC,⟨by rw [p.unit]; norm_num, fun u hu => (hmin u hu).le⟩,?_⟩
  filter_upwards [p.change,p.vdw,eventually_ge_atTop (0:ℝ),hw,
    p.zfh.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with N h hv hN he ht
  obtain ⟨hl,hr,hw,hv',hlm,hrm,_⟩ := h
  have hd := mul_le_mul_of_nonneg_right hD (Real.exp_pos (-N)).le
  refine ⟨⟨by rw [hlm]; linarith,?_⟩,⟨by rw [hrm]; linarith,?_⟩,?_,?_,
    hv.1.trans hd,hv.2.trans hd⟩
  · intro u hu
    rw [hl] at hu
    rw [hw]
    have ht' := p.xd N
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [if_pos rfl,neg_add_rev,Real.exp_add]
      have hz : 0 ∉ p.base.S := by
        intro h
        exact (show ¬ (1:ℝ) ≤ |(0:ℝ)| by norm_num) (p.one_le _ h)
      rw [p.base.off _ hz,zero_add,tiny]
      exact mul_le_mul_of_nonneg_right (by linarith [hmin 1 p.pos,Real.exp_pos (-C)])
        (Real.exp_pos _).le
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
    exact (Real.exp_le_exp.mpr (by linarith : -(N+C) ≤ -C)).trans (hmin u hu).le
  · intro u hu
    rw [hr] at hu
    rw [hv']
    exact he u hu
  · rw [za.zh,hl]
    exact p.wia
  · rw [za.zh,hr]
    exact p.wek
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.Mellin
open Complex (I)
def ve (N : ℝ) (s : ℂ) : ℂ :=
  s ^ (1/2 : ℂ) * ∫ z : ℝ, Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2 /
    (1 + Complex.exp (s/2 - ((N + Real.log (Real.cosh z) : ℝ) : ℂ)))
def tail (N : ℝ) (ζ : ℂ) (F : ℂ → ℂ) : ℂ :=
  (∫ t in (-(5*π))..0, I * ((((3*N/2 : ℝ):ℂ) + t*I)^(-1-I*ζ) *
    F (((3*N/2 : ℝ):ℂ) + t*I))) +
    ∫ t in Ioi (3*N/2), (t:ℂ)^(-1-I*ζ) * F t
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE.Inverse.za
variable {P Q : za} {a d d' : ℝ} {n : ℕ}
lemma wac (P Q : za) : 0 ≤ P.variation Q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma zas (P Q : za) : P.variation Q ≤ P.total + Q.total := by
  have nn (H : za) (u : ℝ) : 0 ≤ H.w u := by
    by_cases h : u ∈ H.S
    · exact (H.pos u h).le
    · exact (H.off u h).symm.le
  have hp : P.total = ∑ u ∈ P.S ∪ Q.S, P.w u :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => P.off u hu
  have hq : Q.total = ∑ u ∈ P.S ∪ Q.S, Q.w u :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => Q.off u hu
  rw [hp,hq,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  simpa only [abs_of_nonneg (nn P u),abs_of_nonneg (nn Q u)] using
    abs_sub (P.w u) (Q.w u)
lemma we.zeb (h : P.we Q a d n) : 0 ≤ d := by
  obtain ⟨u,hu⟩ := P.nonempty
  exact (abs_nonneg _).trans (h.left u hu)
lemma we.mono (h : P.we Q a d n) (hd : d ≤ d') : P.we Q a d' n :=
  ⟨fun u hu => (h.left u hu).trans hd,fun u hu => (h.right u hu).trans hd,h.vba⟩
lemma we.radius (h : P.we Q a d n) {u : ℝ} (hu : u ∈ P.S ∪ Q.S) :
    |u-a| ≤ d := by
  exact (Finset.mem_union.mp hu).elim (h.left u) (h.right u)
lemma van (P Q : za) (f : ℝ → ℂ) :
    (∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * f u) =
    (∑ u ∈ P.S, (P.w u : ℂ) * f u) - ∑ u ∈ Q.S, (Q.w u : ℂ) * f u := by
  simp only [Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · exact (Finset.sum_subset Finset.subset_union_left
      (fun u _ hu => by rw [P.off u hu,Complex.ofReal_zero,zero_mul])).symm
  · exact (Finset.sum_subset Finset.subset_union_right
      (fun u _ hu => by rw [Q.off u hu,Complex.ofReal_zero,zero_mul])).symm
private lemma weu (h : P.we Q a d n) (r : ℝ) {k : ℕ} (hk : k < n) :
    ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
      (((r * (u-a) : ℝ) : ℂ)^k) = 0 := by
  have hm (j : ℕ) (hj : j < n) :
      ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * (u:ℂ)^j = 0 := by
    rw [van,sub_eq_zero]
    exact_mod_cast h.vba j hj
  have hscale (u : ℝ) : ((r*(u-a) : ℝ) : ℂ) = (r:ℂ) * ((u:ℂ) + -(a:ℂ)) := by
    push_cast
    ring
  simp only [hscale,mul_pow,add_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j < n := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk
  calc
    _ = ((r:ℂ)^k * (-(a:ℂ))^(k-j) * (k.choose j : ℂ)) *
        ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) * (u:ℂ)^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    _ = 0 := by rw [hm j hj',mul_zero]
lemma we.cancel (h : P.we Q a d n) (r : ℝ) (c : ℕ → ℂ) :
    ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
      (∑ k ∈ Finset.range n, c k * ((r * (u-a) : ℝ) : ℂ)^k) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  calc
    _ = c k * ∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
        ((r * (u-a) : ℝ) : ℂ)^k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by rw [weu h r (Finset.mem_range.mp hk),mul_zero]
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.za
variable {P Q : za} {s : ℂ} {L d : ℝ}
private lemma vep (hP : P.zc L s) (hQ : Q.zc L s) (y : ℝ) :
    P.R s y - Q.R s y = ∑ u ∈ P.S ∪ Q.S, ((P.w u-Q.w u:ℝ):ℂ) *
      (ek s y u * ((u:ℂ)-P.m s y) * ((u:ℂ)-Q.m s y)) := by
  rw [van,hP.cross y (Q.m s y),hQ.cross y (P.m s y)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
private lemma zhn (hP : P.zc L s) (hQ : Q.zc L s)
    (hd : 0 ≤ d) (h₁ : ∀ u ∈ P.S, |u| ≤ d) (h₂ : ∀ u ∈ Q.S, |u| ≤ d) (y : ℝ) :
    ‖P.R s y - Q.R s y‖ ≤ ∑ u ∈ P.S ∪ Q.S,
      (d+L*d)^2 * |P.w u-Q.w u| * gk s.re y u := by
  rw [vep hP hQ]
  apply norm_sum_le_of_le
  intro u hu
  have hub : ‖(u:ℂ)‖ ≤ d := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Finset.mem_union.mp hu).elim (h₁ u) (h₂ u)
  have hm := (norm_sub_le (u:ℂ) (P.m s y)).trans (add_le_add hub (hP.vae hd h₁ y))
  have hm' := (norm_sub_le (u:ℂ) (Q.m s y)).trans (add_le_add hub (hQ.vae hd h₂ y))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul,wah,mul_assoc (gk _ _ _)]
  have h : ‖(u:ℂ)-P.m s y‖ * ‖(u:ℂ)-Q.m s y‖ ≤ (d+L*d)^2 := by
    rw [pow_two]
    exact mul_le_mul hm hm' (norm_nonneg _) ((norm_nonneg _).trans hm)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (xf _ _ _).le)
    (abs_nonneg _)).trans_eq ?_
  ring
theorem zc.zbl (hP : P.zc L s) (hQ : Q.zc L s)
    (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) (hd : 0 ≤ d)
    (h₁ : ∀ u ∈ P.S, |u| ≤ d) (h₂ : ∀ u ∈ Q.S, |u| ≤ d) :
    ‖P.B s - Q.B s‖ ≤ 2 * ‖s‖ * (d+L*d)^2 * P.variation Q := by
  have hi (u : ℝ) (_ : u ∈ P.S ∪ Q.S) :
      Integrable (fun y => (d+L*d)^2 * |P.w u-Q.w u| * gk s.re y u) :=
    (zj hs u).const_mul _
  have h := norm_integral_le_of_norm_le (integrable_finset_sum _ hi)
    (ae_of_all _ (zhn hP hQ hd h₁ h₂))
  rw [integral_finset_sum _ hi] at h
  simp_rw [integral_const_mul,vaa hs] at h
  rw [← Finset.sum_mul,← Finset.mul_sum] at h
  rw [B,B,← mul_sub,← integral_sub (hP.ze hs) (hQ.ze hs),norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  have hs' := Real.sqrt_pos.mpr hs
  have ht : √‖s‖ ≤ 2 * √s.re := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.sq_sqrt hs.le]⟩
  rw [zau]
  unfold variation
  calc
    _ = √‖s‖ / √s.re * ‖s‖ * (d+L*d)^2 * ∑ u ∈ P.S ∪ Q.S, |P.w u-Q.w u| := by
      field_simp
    _ ≤ _ := by gcongr; exact (div_le_iff₀ hs').mpr ht
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace za
def xe (P : za) (hq : 0 < q) : za where
  S := insert 0 P.S
  w u := P.w u + if u = 0 then q else 0
  nonempty := Finset.insert_nonempty _ _
  pos := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · simp only
      exact add_pos_of_nonneg_of_pos (P.weight_nonneg 0) hq
    exact add_pos_of_pos_of_nonneg (P.pos u hu) (by split <;> positivity)
  off := by
    intro u hu
    rw [Finset.mem_insert, not_or] at hu
    simp [P.off u hu.2, hu.1]
lemma wan (h0 : 0 ∉ P.S) (hq : 0 < q) (f : ℝ → ℂ) :
    (∑ u ∈ (P.xe hq).S, ((P.xe hq).w u : ℂ) * f u) =
      (q : ℂ) * f 0 + ∑ u ∈ P.S, (P.w u : ℂ) * f u := by
  simp only [xe, Finset.sum_insert h0, P.off 0 h0, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have h : u ≠ 0 := by rintro rfl; exact h0 hu
  rw [if_neg h, add_zero]
lemma xbj (h0 : 0 ∉ P.S) (hq : 0 < q) (s : ℂ) (y : ℝ) :
    (P.xe hq).D s y = (q : ℂ) * ek s y 0 + P.D s y :=
  wan h0 hq (ek s y)
lemma wbi (h0 : 0 ∉ P.S) (hq : 0 < q) (S y : ℝ) :
    (P.xe hq).Dpos S y = q * gk S y 0 + P.Dpos S y := by
  apply Complex.ofReal_injective
  rw [← xdc, xbj h0, wbr, xdc]
  push_cast
  rfl
lemma wdq (h0 : 0 ∉ P.S) (hq : 0 < q) (s : ℂ) (y : ℝ) :
    (P.xe hq).N s y = P.N s y := by
  simpa only [N, mul_assoc, Complex.ofReal_zero, mul_zero, zero_add] using
    wan h0 hq (fun u => ek s y u * u)
lemma wbq (hq : 0 < q) (hd : 0 ≤ d)
    (h : ∀ u ∈ P.S, |u| ≤ d) : ∀ u ∈ (P.xe hq).S, |u| ≤ d := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · simpa
  exact h u hu
lemma vcg (h0 : 0 ∉ P.S) {hq : 0 < q} (hg : P.zc L s)
    (hg' : (P.xe hq).zc L s) (y : ℝ) :
    (P.xe hq).R s y - P.R s y =
      q * (ek s y 0 * P.m s y * (P.xe hq).m s y) := by
  rw [hg'.cross y (P.m s y), wan h0 hq, hg.cross y ((P.xe hq).m s y)]
  have he : (∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u : ℂ) - (P.xe hq).m s y) *
      ((u : ℂ) - P.m s y))) =
      ∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u : ℂ) - P.m s y) *
      ((u : ℂ) - (P.xe hq).m s y)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he, add_sub_cancel_right, Complex.ofReal_zero]
  ring
lemma vgt (h0 : 0 ∉ P.S) {hq : 0 < q} (hg : P.zc L s)
    (hg' : (P.xe hq).zc L s) (hp : 0 < s.re) :
    (P.xe hq).B s - P.B s = xx s * q *
      ∫ y : ℝ, ek s y 0 * P.m s y * (P.xe hq).m s y := by
  rw [B, B, ← mul_sub, ← integral_sub (hg'.ze hp) (hg.ze hp)]
  erw [mul_assoc (xx s), ← integral_const_mul (q : ℂ)]
  exact congrArg _ (integral_congr_ae (ae_of_all _ (vcg h0 hg hg')))
lemma vds (hu : u ∈ P.S) (S y : ℝ) : P.w u * gk S y u ≤ P.Dpos S y :=
  Finset.single_le_sum (f := fun x => P.w x * gk S y x)
    (fun x hx => mul_nonneg (P.pos x hx).le (xf _ _ _).le) hu
lemma zc.xe (hg : P.zc L s) (h0 : 0 ∉ P.S) (hq : 0 < q)
    (hL : 1 ≤ L)
    (hsmall : ∀ y, 2*L * (q * gk s.re y 0) ≤ P.Dpos s.re y) :
    (P.xe hq).zc (2*L+1) s := by
  intro y
  rw [wbi h0, xbj h0]
  have hL0 : 0 < L := by linarith
  have hq' : ‖(q : ℂ) * ek s y 0‖ = q * gk s.re y 0 := by
    rw [norm_mul, wah, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have h := norm_sub_norm_le (P.D s y) (-((q : ℂ) * ek s y 0))
  rw [sub_neg_eq_add, norm_neg, add_comm, hq'] at h
  have hh := mul_le_mul_of_nonneg_left h hL0.le
  have hs : q * gk s.re y 0 ≤ ‖(q : ℂ) * ek s y 0 + P.D s y‖ := by
    rw [← mul_le_mul_iff_right₀ hL0]
    linarith only [hg y, hsmall y, hh]
  linarith only [hg y, hsmall y, hh, hs]
end za
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
def xg : Finset ℝ := {1, -1}
def side (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1
lemma zbv (y : ℝ) : side y ∈ xg := by unfold side; split <;> simp [xg]
lemma xey (y : ℝ) : (y-side y)^2 = (|y|-1)^2 := by
  unfold side
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring
lemma zhi (hS : 0 ≤ S) (y : ℝ) :
    gk S y 0 ≤ Real.exp (S/2) * gk S y (side y) := by
  rw [gk, gk, ← Real.exp_add, Real.exp_le_exp, sub_zero, xey]
  nlinarith [mul_nonneg hS (abs_nonneg y), congrArg (fun z => S*z) (sq_abs y)]
lemma vgy (S y : ℝ) :
    gk S y 0 * Real.exp (S * (|y|-3/2)) = Real.exp (-S) * gk S y (side y) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add, sub_zero, xey]
  congr 1
  nlinarith only [congrArg (fun z => S*z) (sq_abs y)]
lemma xhg (hS : 0 ≤ S) (hy : |y| ≤ 3/2) (hu : 2 ≤ |u|) :
    gk S y u ≤ Real.exp (S * (|y|-3/2)) * gk S y (side y) := by
  have h : (2-|y|)^2 ≤ (y-u)^2 := by
    rw [← sq_abs (y-u)]
    apply pow_le_pow_left₀ (by linarith)
    linarith [abs_sub_abs_le_abs_sub u y, abs_sub_comm y u]
  rw [gk, gk, ← Real.exp_add, Real.exp_le_exp, xey]
  nlinarith only [mul_le_mul_of_nonneg_left h hS]
variable (p : Pattern k d)
lemma zaf : xg ⊆ p.base.S := by
  intro x hx
  simp only [xg, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact p.pos
  · exact p.neg
lemma wds (hx : x ∈ xg) : p.base.w x = p.base.w 1 := by
  simp only [xg, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · rfl
  · exact p.pair
lemma xak : 0 ∉ p.base.S := by
  intro h
  have := p.one_le 0 h
  norm_num at this
def core : za where
  S := xg
  w u := if u ∈ xg then p.base.w u else 0
  nonempty := ⟨1, by simp [xg]⟩
  pos u hu := by rw [if_pos hu]; exact p.base.pos _ (p.zaf hu)
  off u hu := if_neg hu
lemma xaa (hu : u ∈ xg) : p.core.w u = p.base.w u := if_pos hu
lemma wda (h : p.base.wa C) : p.core.wa C := by
  constructor
  · have he : p.core.total = ∑ u ∈ xg, p.base.w u :=
      Finset.sum_congr rfl fun _ hu => p.xaa hu
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg p.zaf
      (fun u _ _ => p.base.weight_nonneg u)).trans h.total_le
  · intro u hu
    rw [p.xaa hu]
    exact h.floor u (p.zaf hu)
lemma veg (u : ℝ) (hu : u ∈ p.core.S) : |u| ≤ d :=
  p.bound u (p.zaf hu)
def vk (N : ℝ) : za := p.core.xe (p.xd N)
lemma zfa (N u : ℝ) (hu : u ∈ (p.vk N).S) : |u| ≤ d :=
  za.wbq (p.xd N) (by linarith [p.radius]) p.veg u hu
lemma vab : 0 ∉ p.core.S := fun h => p.xak (p.zaf h)
lemma zdn :
    ∀ᶠ N : ℝ in atTop, p.left N = p.base.xe (p.xd N) := by
  have he {X Y : za} (hS : X.S = Y.S) (hw : X.w = Y.w) : X = Y := by
    cases X
    cases Y
    simp only at hS hw
    congr
  filter_upwards [p.change] with N hN
  exact he hN.1 (funext hN.2.2.1)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
variable (p : Pattern k d)
structure zav (N L : ℝ) (s : ℂ) : Prop where
  base : p.base.zc L s
  core : p.core.zc L s
  full : (p.base.xe (p.xd N)).zc L s
  middle : (p.vk N).zc L s
lemma vel (N t : ℝ) : p.zav N 1 (t : ℂ) :=
  ⟨za.zf _ _, za.zf _ _,
    za.zf _ _, za.zf _ _⟩
lemma zdg (S y : ℝ) : p.base.w 1 * gk S y (side y) ≤ p.base.Dpos S y := by
  simpa only [p.wds (zbv y)] using
    za.vds (p.zaf (zbv y)) S y
lemma zhw (S y : ℝ) : p.base.w 1 * gk S y (side y) ≤ p.core.Dpos S y := by
  have h := za.vds (P := p.core) (u := side y) (zbv y) S y
  rwa [p.xaa (zbv y), p.wds (zbv y)] at h
lemma vcx (N : ℝ) (hS : 0 ≤ S) (y : ℝ) :
    tiny p.base N * gk S y 0 ≤
      2 * Real.exp (-N+S/2) * (p.base.w 1 * gk S y (side y)) := by
  refine (mul_le_mul_of_nonneg_left (zhi hS y) (p.xd N).le).trans_eq ?_
  rw [tiny, Real.exp_add]
  ring
lemma vgk (N : ℝ) (hS : 0 ≤ S) (y : ℝ) :
    tiny p.base N * gk S y 0 ≤ 2 * Real.exp (-N+S/2) * p.base.Dpos S y :=
  (p.vcx N hS y).trans (mul_le_mul_of_nonneg_left (p.zdg S y) (by positivity))
lemma xco (C : ℝ) : ∀ᶠ N : ℝ in atTop,
    8*C*Real.exp (-N/8) ≤ 1 := by
  have h : Tendsto (fun N : ℝ => 8*C*Real.exp (-(N/8))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 8 by norm_num))).const_mul (8*C)
  simpa [neg_div] using h.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
lemma wem (hC : 16 ≤ C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hp : 0 < s.re) (ht : s.re ≤ 7*N/4)
    (hP : p.base.zc (2*C) s) (hQ : p.core.zc (2*C) s) :
    p.zav N (4*C+1) s := by
  have hc : 0 < C := by linarith
  have hm : 2*C ≤ 4*C+1 := by linarith
  have hs (y : ℝ) : 2*(2*C) * (tiny p.base N * gk s.re y 0) ≤
      p.base.w 1 * gk s.re y (side y) := by
    refine (mul_le_mul_of_nonneg_left (p.vcx N hp.le y) (by positivity :
      0 ≤ 2*(2*C))).trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left
      (mul_nonneg (p.base.pos 1 p.pos).le (xf _ _ _).le) ?_
    calc
      _ = 8*C*Real.exp (-N+s.re/2) := by ring
      _ ≤ 8*C*Real.exp (-N/8) := by gcongr; linarith
      _ ≤ 1 := hN
  refine ⟨hP.mono hm, hQ.mono hm, ?_, ?_⟩
  · exact (hP.xe p.xak (p.xd N) (by linarith)
      (fun y => (hs y).trans (p.zdg _ y))).mono (by linarith)
  · exact (hQ.xe p.vab (p.xd N) (by linarith)
      (fun y => (hs y).trans (p.zhw _ y))).mono (by linarith)
lemma zam (hP : p.base.wa C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : zb C s) (ht : s.re < 7*N/4) :
    ∀ᶠ z in 𝓝 s, p.zav N (4*C+1) z := by
  filter_upwards [hP.wae hs, (p.wda hP).wae hs,
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs.pos),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds ht)] with z ha hb hc hd
  exact p.wem hs.xc hN hc hd.le ha hb
def wj (N : ℝ) (s : ℂ) : ℂ :=
  (p.base.xe (p.xd N)).B s - p.base.B s
def zba (N : ℝ) (s : ℂ) : ℂ := (p.vk N).B s - p.core.B s
lemma vbg (hP : p.base.wa C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : zb C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.wj N) s := by
  have hg := p.zam hP hN hs ht
  exact (za.vah hs.pos (hg.mono fun _ h => h.full)).sub (hP.vg hs)
lemma wdw (hP : p.base.wa C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : zb C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.zba N) s := by
  have hg := p.zam hP hN hs ht
  exact (za.vah hs.pos (hg.mono fun _ h => h.middle)).sub
    ((p.wda hP).vg hs)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
variable (p : Pattern k d)
def xcd (P Q : za) : Prop :=
  ∀ f : ℝ → ℂ, (∑ u ∈ P.S, (P.w u : ℂ) * f u) - (∑ u ∈ Q.S, (Q.w u : ℂ) * f u) =
    ∑ u ∈ p.base.S \ xg, (p.base.w u : ℂ) * f u
lemma vef : p.xcd p.base p.core := by
  intro f
  rw [Finset.sum_sdiff_eq_sub p.zaf]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [p.xaa hu]
lemma wes (N : ℝ) :
    p.xcd (p.base.xe (p.xd N)) (p.vk N) := by
  intro f
  rw [vk, za.wan p.xak, za.wan p.vab,
    add_sub_add_left_eq_sub]
  exact p.vef f
private lemma vig (h : p.xcd P Q) (hP : P.zc L s) (hQ : Q.zc L s)
    (y : ℝ) :
    (P.m s y - Q.m s y) * P.D s y =
      ∑ u ∈ p.base.S \ xg, (p.base.w u : ℂ) * (ek s y u * ((u : ℂ) - Q.m s y)) := by
  rw [← h]
  simp only [← mul_assoc, hQ.web, sub_zero]
  rw [sub_mul, za.m, div_mul_cancel₀ _ (hP.D_ne y), mul_comm (Q.m _ _)]
  simp only [za.N, za.D, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
private lemma zhs (y : ℝ) (hp : 0 < s.re) (hy : |y| ≤ 3/2)
    (z : ℂ) (hz : ‖z‖ ≤ L*d) :
    ‖∑ u ∈ p.base.S \ xg, (p.base.w u : ℂ) * (ek s y u * ((u : ℂ)-z))‖ ≤
      Real.exp (s.re*(|y|-3/2)) * gk s.re y (side y) * (d+L*d) := by
  let c := Real.exp (s.re*(|y|-3/2)) * gk s.re y (side y) * (d+L*d)
  calc
    _ ≤ ∑ u ∈ p.base.S \ xg, p.base.w u * c := by
      refine norm_sum_le_of_le _ fun u hu => ?_
      obtain ⟨hu, hno⟩ := Finset.mem_sdiff.mp hu
      have ho : 2 ≤ |u| := by
        rcases p.wew u hu with h|h|h
        · exact (hno (by simp [h, xg])).elim
        · exact (hno (by simp [h, xg])).elim
        exact h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.base.pos u hu).le,
        norm_mul, wah]
      have hn : ‖(u : ℂ) - z‖ ≤ d+L*d :=
        (norm_sub_le _ _).trans (add_le_add (by simpa using p.bound u hu) hz)
      have hh := xf s.re y (side y)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (xhg hp.le hy ho) hn
        (norm_nonneg _) (by positivity)) (p.base.pos u hu).le
    _ ≤ ∑ u ∈ p.base.S, p.base.w u * c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro u hu _
      have hd := p.radius
      have hld := (norm_nonneg z).trans hz
      have hg := xf s.re y (side y)
      unfold c
      exact mul_nonneg (p.base.pos u hu).le
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by rw [← Finset.sum_mul, ← za.total, p.unit, one_mul]
def zi (L : ℝ) := 2*(L*d) + L*(d+L*d)/p.base.w 1
lemma wu (hl : 0 ≤ L) : 0 ≤ p.zi L := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  unfold zi
  positivity
private lemma zid (h : p.xcd P Q) (hP : P.zc L s) (hQ : Q.zc L s)
    (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) (h₁ : ‖P.m s y‖ ≤ L*d)
    (h₂ : ‖Q.m s y‖ ≤ L*d) (h₃ : p.base.Dpos s.re y ≤ P.Dpos s.re y) :
    ‖P.m s y - Q.m s y‖ ≤ p.zi L * Real.exp (s.re*(|y|-3/2)) := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  rcases le_total |y| (3/2) with hy|hy
  · have hh : p.base.w 1 * gk s.re y (side y) ≤ L * ‖P.D s y‖ :=
      (p.zdg s.re y).trans (h₃.trans (hP y))
    rw [zi, ← mul_le_mul_iff_left₀ (norm_pos_iff.mpr (hP.D_ne y)),
      ← norm_mul, p.vig h hP hQ]
    refine (p.zhs y hp hy _ h₂).trans ?_
    calc
      _ = (p.base.w 1 * gk s.re y (side y)) *
          ((d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2))) := by field_simp
      _ ≤ (L * ‖P.D s y‖) * ((d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2))) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = L*(d+L*d)/p.base.w 1 * Real.exp (s.re*(|y|-3/2)) * ‖P.D s y‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← two_mul]
    refine le_trans ?_ (le_mul_of_one_le_right (p.wu hL)
      (Real.one_le_exp_iff.mpr (mul_nonneg hp.le (sub_nonneg.mpr hy))))
    exact le_add_of_nonneg_right (by positivity)
lemma vgn (hg : p.zav N L s) (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) :
    ‖p.base.m s y * (p.base.xe (p.xd N)).m s y -
      p.core.m s y * (p.vk N).m s y‖ ≤
      2*(L*d)*p.zi L * Real.exp (s.re*(|y|-3/2)) := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have ha := hg.base.vae hd p.bound y
  have hb := hg.core.vae hd p.veg y
  have hc := hg.full.vae hd (za.wbq _ hd p.bound) y
  have he := hg.middle.vae hd (p.zfa N) y
  have h₁ := p.zid p.vef hg.base hg.core hL hp y ha hb le_rfl
  have h₃ : p.base.Dpos s.re y ≤ (p.base.xe (p.xd N)).Dpos s.re y := by
    rw [za.wbi p.xak]
    exact le_add_of_nonneg_left (mul_nonneg (p.xd _).le (xf _ _ _).le)
  have h₂ := p.zid (p.wes N) hg.full hg.middle hL hp y hc he h₃
  generalize p.base.m s y = a at *
  generalize p.core.m s y = b at *
  generalize (p.base.xe (p.xd N)).m s y = c at *
  generalize (p.vk N).m s y = e at *
  rw [show a*c - b*e = (a-b)*c + b*(c-e) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul h₁ hc (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul hb h₂ (norm_nonneg _) ((norm_nonneg _).trans hb))).trans_eq (by ring)
private lemma xhu (hg : p.zav N L s) (hL : 0 ≤ L) (hp : 0 < s.re) (y : ℝ) :
    ‖((p.base.xe (p.xd N)).R s y - p.base.R s y) -
      ((p.vk N).R s y - p.core.R s y)‖ ≤
      tiny p.base N * (2*(L*d)*p.zi L) * Real.exp (-s.re) *
      (gk s.re y 1 + gk s.re y (-1)) := by
  have he : gk s.re y (side y) ≤ gk s.re y 1 + gk s.re y (-1) := by
    unfold side
    split
    · exact le_add_of_nonneg_right (xf _ _ _).le
    · exact le_add_of_nonneg_left (xf _ _ _).le
  have hd : 0 ≤ d := by linarith [p.radius]
  have hq := p.xd N
  have hc := p.wu hL
  have hx := p.vgn hg hL hp y
  unfold vk at hx ⊢
  rw [za.vcg p.xak hg.base hg.full,
    za.vcg p.vab hg.core hg.middle, ← mul_sub,
    mul_assoc (ek _ _ _), mul_assoc (ek _ _ _), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hq.le, norm_mul, wah]
  calc
    _ ≤ tiny p.base N * (gk s.re y 0 *
        (2*(L*d)*p.zi L * Real.exp (s.re*(|y|-3/2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (xf _ _ _).le) hq.le
    _ = tiny p.base N * (2*(L*d)*p.zi L) *
        (gk s.re y 0 * Real.exp (s.re*(|y|-3/2))) := by ring
    _ ≤ _ := by rw [vgy, ← mul_assoc]; gcongr
def vu (L : ℝ) := 4 * (2*(L*d)*p.zi L)
lemma xy (hl : 0 ≤ L) : 0 ≤ p.vu L := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hc := p.wu hl
  unfold vu
  positivity
theorem zbx (hg : p.zav N L s) (hL : 0 ≤ L)
    (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re) :
    ‖p.wj N s - p.zba N s‖ ≤
      p.vu L * tiny p.base N * ‖s‖ * Real.exp (-s.re) := by
  let b := 2*(L*d)*p.zi L
  let f := fun y => ((p.base.xe (p.xd N)).R s y - p.base.R s y) -
    ((p.vk N).R s y - p.core.R s y)
  have hi := norm_integral_le_of_norm_le (f := f)
    (((zj hp 1).add (zj hp (-1))).const_mul
      (tiny p.base N * b * Real.exp (-s.re))) (ae_of_all _ (p.xhu hg hL hp))
  erw [integral_const_mul, integral_add (zj hp 1) (zj hp (-1)),
    vaa hp, vaa hp] at hi
  have hq := p.xd N
  have hd : 0 ≤ d := by linarith [p.radius]
  have hc := p.wu hL
  have hb : 0 ≤ b := by unfold b; positivity
  have hrt : √‖s‖/√s.re ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  have h₁ := hg.full.ze hp
  have h₂ := hg.base.ze hp
  have h₃ := hg.middle.ze hp
  have h₄ := hg.core.ze hp
  erw [wj, zba, za.B, za.B, za.B, za.B, ← mul_sub,
    ← mul_sub, ← mul_sub, ← integral_sub h₁ h₂, ← integral_sub h₃ h₄,
    ← integral_sub (h₁.sub h₂) (h₃.sub h₄), norm_mul]
  refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans ?_
  rw [zau]
  calc
    _ = (√‖s‖/√s.re) * (2*b * tiny p.base N * ‖s‖ * Real.exp (-s.re)) := by
      field_simp
      ring
    _ ≤ 2 * (2*b * tiny p.base N * ‖s‖ * Real.exp (-s.re)) :=
      mul_le_mul_of_nonneg_right hrt (by positivity)
    _ = _ := by unfold vu b; ring
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)
def line (x y : ℝ) : ℂ := (x:ℂ) + y * I
@[simp] lemma wd (x y : ℝ) : (line x y).re = x := by simp [line]
@[simp] lemma vd (x y : ℝ) : (line x y).im = y := by simp [line]
@[simp] lemma zk (x : ℝ) : line x 0 = x := by simp [line]
def level (N z : ℝ) := N + Real.log (Real.cosh z)
def expo (ζ : ℂ) : ℂ := -1/2 - I*ζ
def den (a : ℝ) (s : ℂ) : ℂ := 1 + Complex.exp (s/2 - a)
def num (ζ : ℂ) (z : ℝ) (s : ℂ) : ℂ :=
  s ^ expo ζ * Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2
def kernel (N : ℝ) (ζ : ℂ) (z : ℝ) (s : ℂ) : ℂ :=
  num ζ z s / den (level N z) s
def height : ℝ := 5 * π
def start (N : ℝ) := 3 * N / 2
lemma height_pos : 0 < height := by unfold height; positivity
lemma height_le : height ≤ 20 := by unfold height; linarith [Real.pi_lt_four]
lemma wbs (N z : ℝ) : N ≤ level N z :=
  le_add_of_nonneg_right (Real.log_nonneg (Real.one_le_cosh z))
lemma wgp (N z : ℝ) : level N z ≤ N + |z| := by
  apply add_le_add le_rfl
  rw [Real.log_le_iff_le_exp (Real.cosh_pos _),Real.cosh_eq]
  have h := Real.exp_le_exp.mpr (le_abs_self z)
  have h' := Real.exp_le_exp.mpr (neg_le_abs z)
  linarith
lemma whc (ζ : ℂ) : (expo ζ).re = ζ.im-1/2 := by
  simp [expo]
  ring
lemma vhd (ζ : ℂ) : (expo ζ).im = -ζ.re := by simp [expo]
lemma xaq (N : ℝ) (ζ : ℂ) {s : ℂ} (hs : s ≠ 0) :
    s ^ (-1-I*ζ) * ve N s = ∫ z : ℝ, kernel N ζ z s := by
  rw [ve,← mul_assoc,← Complex.cpow_add _ _ hs,
    show -1 - I*ζ + 1/2 = expo ζ by unfold expo; ring]
  erw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by unfold kernel num den level; ring)
lemma xfl {s : ℂ} (hs : s ≠ 0) (ζ : ℂ) :
    ‖s^expo ζ‖ = Real.exp (Real.log ‖s‖ * (ζ.im-1/2) + ζ.re * s.arg) := by
  rw [Complex.cpow_def_of_ne_zero hs,Complex.norm_exp,Complex.mul_re,Complex.log_re,
    Complex.log_im,whc,vhd]
  congr 1
  ring
def zw (B : ℝ) := (|B|+1) * Real.log (8000*(|B|+1))
lemma xcr {B x : ℝ} {ζ s : ℂ} (hζ : |ζ.im| ≤ B) (hl : 1 ≤ ‖s‖)
    (hu : ‖s‖ ≤ 8*x) :
    ‖s^expo ζ‖ ≤ Real.exp (zw B + x/1000 + ζ.re * s.arg) := by
  have h0 : 0 < ‖s‖ := by linarith
  have h : 0 < |B|+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < ‖s‖/(8000*(|B|+1)) by positivity)
  rw [Real.log_div h0.ne' (by positivity)] at ht
  have h₁ : (|B|+1) * (‖s‖/(8000*(|B|+1))) = ‖s‖/8000 := by field_simp
  rw [xfl (norm_pos_iff.mp h0),Real.exp_le_exp]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ Real.log ‖s‖ * (|B|+1) := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp hζ).2,le_abs_self B]) (Real.log_nonneg hl)
    _ ≤ _ := by
      unfold zw
      linarith [mul_le_mul_of_nonneg_left ht h.le]
lemma xec {x : ℝ} {s : ℂ} (ζ : ℂ) (hl : 1 ≤ ‖s‖) (hu : ‖s‖ ≤ 8*x) :
    ‖s^expo ζ‖ ≤ Real.exp (zw |ζ.im| + x/1000 + |ζ.re| * π) := by
  refine (xcr (ζ:=ζ) le_rfl hl hu).trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_arg_le_pi _)
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Mellin
def vf (N : ℝ) (s : ℂ) (z : ℝ) : ℂ :=
  Complex.exp (-(z:ℂ)^2 / (2*s)) * (Real.tanh z : ℂ)^2 / den (level N z) s
lemma zdv (N : ℝ) (s : ℂ) :
    ve N s = s ^ (1/2 : ℂ) * ∫ z : ℝ, vf N s z := rfl
end Mellin
namespace Pattern
open Mellin
private lemma zcv (t y : ℝ) :
    gk t y 1 = gk t y 0 * Real.exp (-t/2) * Real.exp (t*y) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
private lemma wct (t y : ℝ) :
    gk t y (-1) = gk t y 0 * Real.exp (-t/2) * Real.exp (-(t*y)) := by
  rw [gk, gk, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
variable (p : Pattern k d)
def factor (t y : ℝ) := 2 * p.base.w 1 * gk t y 0 * Real.exp (-t/2)
private lemma vhp (t y : ℝ) : 0 < p.factor t y :=
  mul_pos (mul_pos (mul_pos (by norm_num) (p.base.pos _ p.pos))
    (xf _ _ _)) (Real.exp_pos _)
lemma xif (t y : ℝ) :
    p.core.D t y = ((p.factor t y * Real.cosh (t*y) : ℝ) : ℂ) := by
  rw [za.xdc]
  congr 1
  rw [za.Dpos, show p.core.S = {1,-1} from rfl, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1),
    p.xaa (by simp [xg]), p.xaa (by simp [xg]), p.pair,
    zcv, wct, Real.cosh_eq, factor]
  ring
lemma wiw (t y : ℝ) :
    p.core.N t y = ((p.factor t y * Real.sinh (t*y) : ℝ) : ℂ) := by
  rw [za.N, show p.core.S = {1,-1} from rfl, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1),
    p.xaa (by simp [xg]), p.xaa (by simp [xg]), p.pair,
    wbr, wbr, zcv, wct, Real.sinh_eq, factor]
  push_cast
  ring
lemma zhx (t y : ℝ) : p.core.m t y = (Real.tanh (t*y) : ℂ) := by
  rw [za.m, p.xif, p.wiw, ← Complex.ofReal_div,
    mul_div_mul_left _ _ (p.vhp _ _).ne', Real.tanh_eq_sinh_div_cosh]
private lemma wgw (N t y : ℝ) :
    tiny p.base N * gk t y 0 = p.factor t y * Real.cosh (t*y) *
      Real.exp (t/2 - Mellin.level N (t*y)) := by
  rw [tiny, factor, Mellin.level, Real.exp_sub, Real.exp_add, Real.exp_log (Real.cosh_pos _),
    neg_div, Real.exp_neg, Real.exp_neg]
  have hc := Real.cosh_pos (t*y)
  field_simp
lemma vhf (N t y : ℝ) :
    (p.vk N).D t y = p.core.D t y * den (Mellin.level N (t*y)) t := by
  rw [vk, za.xbj p.vab, wbr, ← Complex.ofReal_mul,
    p.wgw, p.xif, den]
  push_cast
  ring
lemma zhj (N t y : ℝ) :
    (p.vk N).m t y = (Real.tanh (t*y) : ℂ) / den (Mellin.level N (t*y)) t := by
  rw [← p.zhx, za.m, p.vhf, vk, za.wdq p.vab,
    za.m, div_div]
private lemma xgo (N : ℝ) (ht : 0 < t) (y : ℝ) :
    ek t y 0 * p.core.m t y * (p.vk N).m t y = vf N t (t*y) := by
  have he : ek t y 0 = Complex.exp (-((t*y : ℝ) : ℂ)^2 / (2*(t : ℂ))) := by
    rw [ek]
    congr 1
    push_cast
    have htc := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  rw [he, p.zhx, p.zhj, vf]
  ring
lemma zdf (N : ℝ) (ht : 0 < t) :
    p.zba N t = (tiny p.base N : ℂ) / (√(2*π) : ℝ) * ve N t := by
  have hp : 0 < (t : ℂ).re := ht
  have h := p.vel N t
  have he : (∫ y : ℝ, ek t y 0 * p.core.m t y * (p.vk N).m t y) =
      (t : ℂ)⁻¹ * ∫ z : ℝ, vf N t z := by
    simp_rw [p.xgo N ht]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ht)]
    erw [Complex.real_smul, Complex.ofReal_inv]
  rw [zba, vk, za.vgt p.vab h.core h.middle hp]
  unfold vk at he
  rw [he, xx, zdv]
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Mellin
lemma zbm (hN : Real.exp (-N/8) ≤ 1/2)
    (ht : s.re ≤ 7*N/4) (z : ℝ) : 1/2 ≤ ‖den (level N z) s‖ := by
  have he : ‖Complex.exp (s/2 - level N z)‖ ≤ 1/2 := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re]
    exact (Real.exp_le_exp.mpr (by linarith [wbs N z])).trans hN
  have h := norm_sub_norm_le (1 : ℂ) (-Complex.exp (s/2 - level N z))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h
  unfold den
  linarith
lemma xds (z : ℝ) : |Real.tanh z| ≤ 1 :=
  abs_le.mpr ⟨(Real.neg_one_lt_tanh z).le, (Real.tanh_lt_one z).le⟩
lemma wey (hN : Real.exp (-N/8) ≤ 1/2) (ht : s.re ≤ 7*N/4)
    {a : ℝ} (ha : 2*a ≤ s⁻¹.re) (z : ℝ) :
    ‖vf N s z‖ ≤ 2 * Real.exp (-a*z^2) := by
  have he : ‖Complex.exp (-(z : ℂ)^2/(2*s))‖ ≤ Real.exp (-a*z^2) := by
    have hh : -(z : ℂ)^2/(2*s) = ((-(z^2/2) : ℝ) : ℂ) * s⁻¹ := by
      push_cast
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hh, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg z)]
  have hd := zbm hN ht z
  rw [vf, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (by linarith : 0 < ‖den (level N z) s‖)]
  calc
    _ ≤ Real.exp (-a*z^2) * 1^2 :=
      mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) (xds z) 2)
        (sq_nonneg _) (Real.exp_pos _).le
    _ = 2 * Real.exp (-a*z^2) * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
lemma xdo (hN : Real.exp (-N/8) ≤ 1/2) (hp : 0 < s.re)
    (ht : s.re < 7*N/4) : AnalyticAt ℂ (ve N) s := by
  have hs : s ≠ 0 := by rintro rfl; simp at hp
  have hi : 0 < s⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hp (Complex.normSq_pos.mpr hs)
  let a := s⁻¹.re/4
  have ha : 0 < a := by unfold a; positivity
  have hm : ∀ z, AEStronglyMeasurable (vf N z) volume := by
    intro z
    apply Measurable.aestronglyMeasurable
    unfold vf den level
    simp_rw [Real.tanh_eq]
    fun_prop
  refine (xbo hp (1/2)).mul (wz (F := vf N)
    ((integrable_exp_neg_mul_sq ha).const_mul 2) hm ?_)
  have hci : ContinuousAt (fun z : ℂ => z⁻¹.re) s :=
    Complex.continuous_re.continuousAt.comp (continuousAt_id.inv₀ hs)
  have hlow : 2*a < s⁻¹.re := by unfold a; linarith
  filter_upwards [hci.eventually (lt_mem_nhds hlow),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds ht),
    eventually_ne_nhds hs] with z hzi hzt hz
  intro x
  have hd : den (level N x) z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (zbm hN hzt.le x))
  refine ⟨?_, wey hN hzt.le hzi.le x⟩
  unfold vf
  refine DifferentiableAt.div ?_ ?_ hd
  · fun_prop (disch := simp [hz])
  · unfold den
    fun_prop
end Mellin
lemma zb.convex (A : ℝ) : Convex ℝ {s : ℂ | zb A s} := by
  intro z hz w hw a b ha hb hab
  change zb A z at hz
  change zb A w at hw
  constructor
  · exact hz.xc
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hz.pos.le) (mul_pos hb' hw.pos)
    · exact add_pos_of_pos_of_nonneg (mul_pos h hz.pos) (mul_nonneg hb hw.pos.le)
  · simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hz.angle ha)
      (mul_le_mul_of_nonneg_left hw.angle hb)).trans_eq (by ring)
namespace Pattern
variable (p : Pattern k d)
private lemma zde (N : ℝ) (ht : 0 < t) :
    ∃ᶠ z in 𝓝[≠] (t : ℂ), p.zba N z =
      (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.ve N z := by
  have htend : Tendsto Complex.ofReal (𝓝[>] t) (𝓝[≠] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h => (show t < u from hu).ne' (Complex.ofReal_injective h)
  apply htend.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact p.zdf N (ht.trans hu)
theorem vdn (hP : p.base.wa C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : zb C s) (ht : s.re < 7*N/4) :
    p.zba N s = (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.ve N s := by
  let V := {z : ℂ | zb C z} ∩ {z | z.re < 7*N/4}
  have hc : Convex ℝ V := (zb.convex C).inter (convex_halfSpace_re_lt (7*N/4))
  have hn : Real.exp (-N/8) ≤ 1/2 := by
    nlinarith [hs.xc, Real.exp_pos (-N/8)]
  have h₁ : AnalyticOnNhd ℂ (p.zba N) V := fun _ hz =>
    p.wdw hP hN hz.1 hz.2
  have h₂ : AnalyticOnNhd ℂ (fun z => (tiny p.base N : ℂ) / (√(2*π) : ℝ) *
      Mellin.ve N z) V := fun _ hz =>
    analyticAt_const.mul (Mellin.xdo hn (show zb C _ from hz.1).pos hz.2)
  have hm : (s.re : ℂ) ∈ V := ⟨zb.ofReal hs.xc hs.pos, ht⟩
  exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ hc.isPreconnected hm
    (p.zde N hs.pos) ⟨hs, ht⟩
def vi (N : ℝ) (s : ℂ) : ℂ :=
  (tiny p.base N : ℂ) / (√(2*π) : ℝ) * Mellin.ve N s
theorem wha (hP : p.base.wa C) (hN : 8*C*Real.exp (-N/8) ≤ 1)
    (hs : zb C s) (ht : s.re < 7*N/4) :
    ‖p.wj N s - p.vi N s‖ ≤
      p.vu (4*C+1) * tiny p.base N * ‖s‖ * Real.exp (-s.re) := by
  rw [vi, ← p.vdn hP hN hs ht]
  exact p.zbx (p.zam hP hN hs ht).self_of_nhds
    (by linarith [hs.xc]) hs.pos hs.norm_le
theorem vbw (N : ℝ) (ht : 0 < t) :
    ‖p.wj N t - p.vi N t‖ ≤
      p.vu 1 * tiny p.base N * t * Real.exp (-t) := by
  rw [vi, ← p.zdf N ht]
  have he : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  simpa only [he, Complex.ofReal_re] using p.zbx (p.vel N t)
    zero_le_one ht (by rw [he, Complex.ofReal_re]; linarith)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real
namespace MMSE.Inverse.za
private def wam (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0
variable {P Q : za} {a d r C : ℝ} {n : ℕ} {f : ℂ → ℂ}
private lemma viq (hf : Differentiable ℂ f)
    (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) (j : ℕ) :
    ‖wam f j‖ ≤ C * (1/2)^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0:ℝ) < 2) (hf.diffContOnCl (s:=ball (0:ℂ) 2))
    (fun z hz => hb z (by simpa only [mem_sphere,dist_zero_right] using (mem_sphere.mp hz).le))
  rw [wam,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),
    one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc]
  exact h
private lemma veb (hf : Differentiable ℂ f) (hc : 0 ≤ C)
    (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖f w - ∑ j ∈ Finset.range k, wam f j * w^j‖ ≤ 2*C*‖w‖^k := by
  have hz : w ∈ ball (0:ℂ) 2 := by simpa [mem_ball] using hw.trans_lt (by norm_num : (1:ℝ) < 2)
  have hs : HasSum (fun j => wam f j * w^j) (f w) := by
    refine (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz).congr_fun fun j => ?_
    simp only [wam,smul_eq_mul,sub_zero]
    ring
  have he := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at he
  rw [← he, add_sub_cancel_left]
  have hh : HasSum (fun j : ℕ => C*‖w‖^k * (1/2)^j) (2*C*‖w‖^k) := by
    have h := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
      (by norm_num)).mul_left (C*‖w‖^k)
    convert h using 1
    all_goals first | rfl | ring
  have ht (j : ℕ) : ‖wam f (j+k) * w^(j+k)‖ ≤ C * ‖w‖^k * (1/2)^j := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ C*(1/2)^j * ‖w‖^k := mul_le_mul
        ((viq hf hb _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j k)) hc))
        (pow_le_pow_of_le_one (norm_nonneg _) hw (Nat.le_add_left k j))
        (by positivity) (by positivity)
      _ = _ := by ring
  exact (Summable.of_norm_bounded hh.summable ht).hasSum.norm_le_of_bounded hh ht
lemma we.xez (h : P.we Q a d n) (hr : 0 ≤ r) (hd : r*d ≤ 1)
    (hf : Differentiable ℂ f) (hc : 0 ≤ C) (hb : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ C) :
    ‖(∑ u ∈ P.S, (P.w u : ℂ) * f ((r * (u-a) : ℝ) : ℂ)) -
      ∑ u ∈ Q.S, (Q.w u : ℂ) * f ((r * (u-a) : ℝ) : ℂ)‖ ≤
      2*C*(r*d)^n * P.variation Q := by
  rw [← van,← sub_zero (∑ u ∈ P.S ∪ Q.S, ((P.w u - Q.w u : ℝ) : ℂ) *
    f ((r*(u-a) : ℝ) : ℂ)),← h.cancel r (wam f),← Finset.sum_sub_distrib]
  unfold variation
  rw [Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun u hu => ?_)
  have hw : ‖((r * (u-a) : ℝ) : ℂ)‖ ≤ r*d := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (h.radius hu) hr
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm |P.w u-Q.w u|]
  exact mul_le_mul_of_nonneg_right ((veb hf hc hb (hw.trans hd) n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)))
    (abs_nonneg _)
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.za
namespace LocalEstimate
def test (z p q : ℂ) (v : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(z * ((v:ℂ)-w)^2 / 2)) * (w-p) * (w-q)
def wak : ℝ := 32 * 1001^2 * Real.exp 10
lemma xbx : 0 < wak := by unfold wak; positivity
variable {z p q w s : ℂ} {A v r d a u y : ℝ}
lemma vid (z p q : ℂ) (v : ℝ) : Differentiable ℂ (test z p q v) := by
  unfold test
  fun_prop
private lemma wgv (hz : ‖z‖ = 1) (hz' : 1/2 ≤ z.re) (v : ℝ) (hw : ‖w‖ ≤ 2) :
    ‖Complex.exp (-(z * ((v:ℂ)-w)^2 / 2))‖ ≤ Real.exp (10 - v^2/8) := by
  rw [Complex.norm_exp,Real.exp_le_exp]
  rw [show -(z * ((v:ℂ)-w)^2 / 2) =
    -(z * (v:ℂ)^2 / 2) + z*w*(v:ℂ) + -(z*w^2/2) by ring,
    Complex.add_re,Complex.add_re]
  have h₁ : (-(z * (v:ℂ)^2 / 2)).re ≤ -v^2 / 4 := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.neg_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg v)]
  have h₂ : (z*w*(v:ℂ)).re ≤ 2 * |v| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have h₃ : (-(z*w^2/2)).re ≤ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg,norm_div,norm_mul,hz,one_mul,norm_pow]
    norm_num
    nlinarith [norm_nonneg w]
  nlinarith [sq_nonneg (|v|-8),sq_abs v]
private lemma wfi (hA : 16 ≤ A) (hp : ‖p‖ ≤ 1000*A^2*(2+|v|) + |v|)
    (hw : ‖w‖ ≤ 2) : ‖w-p‖ ≤ 1001*A^2*(2+|v|) := by
  refine (norm_sub_le ..).trans ((add_le_add hw hp).trans ?_)
  have h : 1 ≤ A^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2+|v| by positivity)]
private lemma wik (v : ℝ) :
    Real.exp (10-v^2/8) * (2+|v|)^2 ≤ 32 * Real.exp 10 * Real.exp (-(1/16)*v^2) := by
  have h : (2+|v|)^2 ≤ 32 * Real.exp (v^2/16) := by
    nlinarith [sq_abs v,sq_nonneg (|v|-2),Real.add_one_le_exp (v^2/16)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  congr 2
  ring
lemma vio (hA : 16 ≤ A) (hz : ‖z‖ = 1) (hz' : 1/2 ≤ z.re)
    (hp : ‖p‖ ≤ 1000*A^2*(2+|v|) + |v|) (hq : ‖q‖ ≤ 1000*A^2*(2+|v|) + |v|)
    (w : ℂ) (hw : ‖w‖ ≤ 2) :
    ‖test z p q v w‖ ≤ wak * A^4 * Real.exp (-(1/16)*v^2) := by
  rw [test,norm_mul,norm_mul]
  calc
    _ ≤ Real.exp (10-v^2/8) * (1001*A^2*(2+|v|)) * (1001*A^2*(2+|v|)) :=
      mul_le_mul (mul_le_mul (wgv hz hz' v hw) (wfi hA hp hw)
        (norm_nonneg _) (Real.exp_nonneg _)) (wfi hA hq hw) (norm_nonneg _) (by positivity)
    _ = (1001^2*A^4)*(Real.exp (10-v^2/8) * (2+|v|)^2) := by ring
    _ ≤ (1001^2*A^4)*(32*Real.exp 10*Real.exp (-(1/16)*v^2)) :=
      mul_le_mul_of_nonneg_left (wik v) (by positivity)
    _ = _ := by unfold wak; ring
lemma wel (hr : 0 < r) (he : r^2 = ‖s‖) (hs : ‖s‖ ≤ 2*s.re) :
    ‖s / (r:ℂ)^2‖ = 1 ∧ 1/2 ≤ (s / (r:ℂ)^2).re := by
  rw [← Complex.ofReal_pow,norm_div,Complex.norm_of_nonneg (sq_nonneg r),
    Complex.div_ofReal_re]
  constructor
  · rw [← he,div_self (by positivity)]
  · rw [le_div_iff₀ (by positivity),he]
    linarith
lemma zct (hr : 0 ≤ r) (hr' : √s.re ≤ r) (hd : r*d ≤ 1) (hu : |u-a| ≤ d)
    (hp : r * ‖p-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|)) :
    ‖(r:ℂ)*(p-(a:ℂ))‖ ≤ 1000*A^2*(2+|r*(y-a)|) + |r*(y-a)| := by
  have h : √s.re * |y-u| ≤ r*|y-a| + 1 := by
    calc
      _ ≤ r*|y-u| := mul_le_mul_of_nonneg_right hr' (abs_nonneg _)
      _ ≤ r*(|y-a|+|u-a|) := by
        apply mul_le_mul_of_nonneg_left _ hr
        rw [show y-u = (y-a)-(u-a) by ring]
        exact abs_sub _ _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hu hr).trans hd)
  rw [norm_mul,Complex.norm_of_nonneg hr,abs_mul,abs_of_nonneg hr]
  have ht := norm_sub_le (p-(y:ℂ)) ((a:ℂ)-(y:ℂ))
  rw [sub_sub_sub_cancel_right,norm_sub_rev (a:ℂ),← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at ht
  refine (mul_le_mul_of_nonneg_left ht hr).trans ?_
  rw [mul_add]
  exact add_le_add (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) le_rfl
lemma why (s p q : ℂ) (a y u : ℝ) (hr : 0 < r) :
    test (s/(r:ℂ)^2) ((r:ℂ)*(p-a)) ((r:ℂ)*(q-a)) (r*(y-a)) ((r*(u-a):ℝ):ℂ) =
      (r:ℂ)^2 * (ek s y u * ((u:ℂ)-p) * ((u:ℂ)-q)) := by
  unfold test ek
  push_cast
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [show s/(r:ℂ)^2 * ((r:ℂ)*((y:ℂ)-a) - (r:ℂ)*((u:ℂ)-a))^2 =
      s * ((y:ℂ)-u)^2 by field_simp; ring]
  ring
end LocalEstimate
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.za
variable {P Q : za} {p q s : ℂ} {A a d y r : ℝ} {n : ℕ}
  {ι : Type*} {I : Finset ι} {H J : ι → za}
namespace LocalEstimate
private def zbk (P : za) (s : ℂ) (y : ℝ) (p q : ℂ) : ℂ :=
  ∑ u ∈ P.S, (P.w u : ℂ) * (ek s y u * ((u:ℂ)-p) * ((u:ℂ)-q))
private lemma vfd (h : P.xi I H) (s : ℂ) (y : ℝ) (p q : ℂ) :
    zbk P s y p q = ∑ i ∈ I, zbk (H i) s y p q :=
  h.sum _
private lemma xhq (P : za) (s : ℂ) (y : ℝ) (p q : ℂ) :
    zbk P s y p q = zbk P s y q p :=
  Finset.sum_congr rfl fun _ _ => by ring
private lemma zeq (P : za) (s p q : ℂ) (a y : ℝ) (hr : 0 < r) :
    (∑ u ∈ P.S, (P.w u : ℂ) *
      test (s/(r:ℂ)^2) ((r:ℂ)*(p-a)) ((r:ℂ)*(q-a)) (r*(y-a)) ((r*(u-a):ℝ):ℂ)) =
      (r:ℂ)^2 * zbk P s y p q := by
  rw [zbk,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [why s p q a y u hr,mul_left_comm]
private lemma zeu (hm : P.we Q a d n)
    (hA : 16 ≤ A) (hr : 0 < r) (he : r^2 = ‖s‖) (hs : ‖s‖ ≤ 2*s.re)
    (hp : ∀ u ∈ P.S, r * ‖p-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|))
    (hq : ∀ u ∈ Q.S, r * ‖q-(y:ℂ)‖ ≤ 1000*A^2*(1+√s.re*|y-u|))
    (hd : r*d ≤ 1) :
    ‖(r:ℂ)^2 * (zbk P s y p q - zbk Q s y p q)‖ ≤
       2 * wak * A^4 * (r*d)^n * P.variation Q * gk (r^2/8) y a := by
  have hr' : √s.re ≤ r := Real.sqrt_le_iff.mpr ⟨hr.le,by rw [he]; exact s.re_le_norm⟩
  obtain ⟨hu,hu'⟩ := P.nonempty
  obtain ⟨hv,hv'⟩ := Q.nonempty
  have h₁ := zct hr.le hr' hd (hm.left hu hu') (hp hu hu')
  have h₂ := zct hr.le hr' hd (hm.right hv hv') (hq hv hv')
  obtain ⟨hz,hz'⟩ := wel hr he hs
  have hc : 0 ≤ wak * A^4 * Real.exp (-(1/16)*(r*(y-a))^2) :=
    mul_nonneg (mul_nonneg xbx.le (by positivity)) (Real.exp_nonneg _)
  have ht := hm.xez hr.le hd (vid _ _ _ _) hc (vio hA hz hz' h₁ h₂)
  rw [zeq P _ _ _ _ _ hr,zeq Q _ _ _ _ _ hr,← mul_sub] at ht
  refine ht.trans_eq ?_
  rw [gk,show -(r^2/8 * (y-a)^2 /2) = -(1/16)*(r*(y-a))^2 by ring]
  ring
private lemma pointwise (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hP : P.zc (2*A) s) (hQ : Q.zc (2*A) s)
    (hp : P.wa A) (hq : Q.wa A)
    (h : P.xi I H) (j : Q.xi I J) {c : ι → ℝ}
    (hm : ∀ i ∈ I, (H i).we (J i) (c i) d n) (hd : √‖s‖*d ≤ 1)
    (hr : 0 < √‖s‖) (y : ℝ) :
    ‖(√‖s‖ : ℂ)^2 * (P.R s y - Q.R s y)‖ ≤
      ∑ i ∈ I, 2 * wak * A^4 * (√‖s‖*d)^n *
        (H i).variation (J i) * gk ((√‖s‖)^2/8) y (c i) := by
  have h₁ : P.R s y = zbk P s y (P.m s y) (Q.m s y) := hP.cross y _
  have h₂ : Q.R s y = zbk Q s y (P.m s y) (Q.m s y) :=
    (hQ.cross y _).trans (xhq Q s y _ _)
  rw [h₁,h₂,vfd h,vfd j,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i hi
  exact zeu (hm i hi) hA hr (Real.sq_sqrt (norm_nonneg _)) hn
    (fun u hu => hP.wcl hp hA hs hn y (h.mem hi hu))
    (fun u hu => hQ.wcl hq hA hs hn y (j.mem hi hu)) hd
private lemma zex (hs : 0 < s.re)
    (hP : P.zc (2*A) s) (hQ : Q.zc (2*A) s) :
    ‖P.B s - Q.B s‖ =
      √‖s‖ / √(2*π) * ‖∫ y, (√‖s‖:ℂ)^2 * (P.R s y - Q.R s y)‖ := by
  rw [B,B,← mul_sub,← integral_sub (hP.ze hs) (hQ.ze hs)]
  erw [integral_const_mul ((√‖s‖:ℂ)^2) (fun y : ℝ => P.R s y - Q.R s y)]
  rw [norm_mul,zau,norm_mul,norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  ring_nf
private lemma vdl (hr : 0 < r) (b : ι → ℝ) (c : ι → ℝ)
    {F : ℝ → ℂ} (hb : ∀ i ∈ I, 0 ≤ b i)
    (h : ∀ y, ‖F y‖ ≤ ∑ i ∈ I, b i * gk (r^2/8) y (c i)) :
    r / √(2*π) * ‖∫ y, F y‖ ≤ 3 * ∑ i ∈ I, b i := by
  have hr' : 0 < r^2/8 := by positivity
  have hi (i : ι) (_ : i ∈ I) : Integrable (fun y => b i * gk (r^2/8) y (c i)) :=
    (zj hr' (c i)).const_mul _
  have ht := norm_integral_le_of_norm_le (integrable_finset_sum I hi) (ae_of_all _ h)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r / √(2*π))).trans ?_
  rw [integral_finset_sum I hi,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [integral_const_mul,vaa hr',Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hr.le]
  calc
    _ = √8 * b i := by field_simp
    _ ≤ 3 * b i := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (hb i hi')
end LocalEstimate
open LocalEstimate
def vc : ℝ := 6 * wak
lemma vh : 0 < vc :=
  mul_pos (by norm_num) xbx
theorem zc.wx (hP : P.zc (2*A) s) (hQ : Q.zc (2*A) s)
    (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hp : P.wa A) (hq : Q.wa A)
    (h : P.xi I H) (j : Q.xi I J) {c : ι → ℝ}
    (hm : ∀ i ∈ I, (H i).we (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤
      vc * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) := by
  have hr := Real.sqrt_pos.mpr (hs.trans_le s.re_le_norm)
  have hb (i : ι) (hi : i ∈ I) :
      0 ≤ 2 * wak * A^4 * (√‖s‖*d)^n * (H i).variation (J i) := by
    have hd' := (hm i hi).zeb
    have hc := xbx
    exact mul_nonneg (by positivity) (wac _ _)
  rw [zex hs hP hQ]
  refine (vdl hr _ _ hb (pointwise hA hs hn hP hQ hp hq h j hm hd hr)).trans_eq ?_
  rw [← Finset.mul_sum,vc]
  ring
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.za
variable {P Q : za} {s : ℂ} {A a d : ℝ} {n : ℕ}
  {ι : Type*} {I : Finset ι} {H J : ι → za} {c : ι → ℝ}
private lemma wdd (P : za) : P.xi {()} (fun _ => P) := by
  intro u
  simp
theorem zc.zbg (hP : P.zc (2*A) s) (hQ : Q.zc (2*A) s)
    (hA : 16 ≤ A) (hs : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hp : P.wa A) (hq : Q.wa A)
    (hm : P.we Q a d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ vc * A^4 * (√‖s‖*d)^n * P.variation Q := by
  simpa using hP.wx hQ hA hs hn hp hq (wdd P) (wdd Q)
    (c:=fun _ => a) (fun _ _ => hm) hd
theorem wx (hs : zb A s) (hP : P.wa A) (hQ : Q.wa A)
    (h : P.xi I H) (j : Q.xi I J)
    (hm : ∀ i ∈ I, (H i).we (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤
      vc * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) :=
  (hP.zv hs).wx (hQ.zv hs) hs.xc hs.pos hs.norm_le hP hQ h j hm hd
theorem we.wx (hm : P.we Q a d n) (hs : zb A s)
    (hP : P.wa A) (hQ : Q.wa A) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ vc * A^4 * (√‖s‖*d)^n * P.variation Q :=
  (hP.zv hs).zbg (hQ.zv hs) hs.xc hs.pos hs.norm_le hP hQ hm hd
lemma xi.zas (h : P.xi I H) (j : Q.xi I J) :
    (∑ i ∈ I, (H i).variation (J i)) ≤ P.total + Q.total := by
  rw [h.total,j.total,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => za.zas _ _
theorem xdh (hs : zb A s) (hP : P.wa A) (hQ : Q.wa A)
    (h : P.xi I H) (j : Q.xi I J)
    (hm : ∀ i ∈ I, (H i).we (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖P.B s - Q.B s‖ ≤ 4 * vc * A^4 * (√‖s‖*d)^n := by
  obtain ⟨u,hu⟩ := P.nonempty
  obtain ⟨i,hi,_⟩ := h.cover hu
  have hdn := (hm i hi).zeb
  have hc := vh
  refine (wx hs hP hQ h j hm hd).trans ?_
  have hv := (h.zas j).trans (add_le_add hP.total_le hQ.total_le)
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
theorem wbv (hs : zb A s)
    (hP : P.wa A) (hQ : Q.wa A)
    (h : P.xi I H) (j : Q.xi I J)
    (hH : ∀ i ∈ I, (H i).wa A) (hJ : ∀ i ∈ I, (J i).wa A)
    (hm : ∀ i ∈ I, (H i).we (J i) (c i) d n) (hd : √‖s‖*d ≤ 1) :
    ‖(P.B s - Q.B s) - ∑ i ∈ I, ((H i).B s - (J i).B s)‖ ≤
      8 * vc * A^4 * (√‖s‖*d)^n := by
  obtain ⟨u,hu⟩ := P.nonempty
  obtain ⟨i,hi,_⟩ := h.cover hu
  have hdn := (hm i hi).zeb
  have hc := vh
  have h₁ := xdh hs hP hQ h j hm hd
  have h₂ : ‖∑ i ∈ I, ((H i).B s - (J i).B s)‖ ≤
      vc * A^4 * (√‖s‖*d)^n * ∑ i ∈ I, (H i).variation (J i) := by
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ fun k hk => (hm k hk).wx hs (hH k hk) (hJ k hk) hd
  have hv := (h.zas j).trans (add_le_add hP.total_le hQ.total_le)
  refine (norm_sub_le ..).trans ((add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hv (by positivity)))).trans_eq ?_)
  ring
end MMSE.Inverse.za
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
variable (p : Pattern k d)
structure va (C N : ℝ) : Prop where
  level : 16 ≤ C
  xc : 8*C ≤ N
  small : 8*C*Real.exp (-N/8) ≤ 1
  base : p.base.wa C
  left : (p.left N).wa (N+C)
  right : (p.right N).wa C
  zbi : p.left N = p.base.xe (p.xd N)
  zd : (p.right N).S = p.base.S
  zgi : ∀ u, (p.left N).w u = p.base.w u + if u = 0 then tiny p.base N else 0
  xfv : ∀ u, (p.right N).w u = p.base.w u + tiny p.base N * p.v u
  matched : (p.left N).we (p.right N) 0 d k
  xib : (p.left N).zh 1
  xgq : (p.right N).zh 1
  diff : (p.left N).variation (p.right N) ≤ C * Real.exp (-N)
  ord : (p.right N).variation p.base ≤ C * Real.exp (-N)
lemma xt : ∃ C : ℝ, 16 ≤ C ∧ ∀ᶠ N : ℝ in atTop, p.va C N := by
  obtain ⟨C, hC, hP, hf⟩ := p.regular
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, p.change, p.zdn, xco C,
    eventually_ge_atTop (8*C)] with N h he hi hs hn
  obtain ⟨hl, hr, hsl, hsr, hv, hv'⟩ := h
  obtain ⟨_, hS, hwl, hwr, _, _, hmatch⟩ := he
  exact ⟨hC, hn, hs, hP, hl, hr, hi, hS, hwl, hwr, hmatch, hsl, hsr, hv, hv'⟩
def wh (N : ℝ) (s : ℂ) := p.base.B s - (p.right N).B s
def normalized (N t : ℝ) := p.vb N t / ((tiny p.base N * t : ℝ) : ℂ)
def zak (C : ℝ) := 2 * (d+d)^2 * C / (2*p.base.w 1)
def xr (C : ℝ) := za.vc * 2^4 * C * d^k / (2*p.base.w 1)
def xu := 4 * (10:ℝ)^10 * 2^4 / (2*p.base.w 1)
lemma xam (hC : 0 < C) : 0 ≤ p.zak C := by
  have hw := p.base.pos 1 p.pos
  unfold zak
  positivity
lemma zz (hC : 0 < C) : 0 ≤ p.xr C := by
  have hw := p.base.pos 1 p.pos
  have hd : 0 < d := by linarith [p.radius]
  have hc := za.vh
  unfold xr
  positivity
lemma waz : 0 ≤ p.xu := by
  have hw := p.base.pos 1 p.pos
  unfold xu
  positivity
variable {p}
namespace va
lemma vr (h : p.va C N) : 0 < C := by linarith [h.level]
lemma xl (h : p.va C N) : 0 < N := by linarith [h.level, h.xc]
lemma N_ge (h : p.va C N) : 1 ≤ N := by linarith [h.level, h.xc]
lemma xaf (h : p.va C N) : (p.right N).wa (N+C) := by
  refine ⟨h.right.total_le, fun u hu => ?_⟩
  exact (Real.exp_le_exp.mpr (by linarith [h.xl] : -(N+C) ≤ -C)).trans
    (h.right.floor u hu)
lemma vbc (h : p.va C N) : ∀ u ∈ (p.left N).S, |u| ≤ d := by
  simpa only [sub_zero] using h.matched.left
lemma xap (h : p.va C N) : ∀ u ∈ (p.right N).S, |u| ≤ d := by
  simpa only [sub_zero] using h.matched.right
lemma xej (h : p.va C N) : (p.left N).S = insert 0 p.base.S := by
  rw [h.zbi]
  rfl
lemma split (h : p.va C N) (s : ℂ) :
    p.vb N s = p.wj N s + p.wh N s := by
  rw [vb, h.zbi, wj, wh]
  ring
lemma xel (h : p.va C N) (hs : zb C s) (ht : s.re < 7*N/4) :
    (p.left N).zc (4*C+1) s := by
  rw [h.zbi]
  exact (p.zam h.base h.small hs ht).self_of_nhds.full
lemma zs (h : p.va C N) (hs : zb C s) (ht : s.re < 7*N/4) :
    AnalyticAt ℂ (p.vb N) s := by
  rw [show p.vb N = fun z => p.wj N z + p.wh N z from funext h.split]
  exact (p.vbg h.base h.small hs ht).add
    ((h.base.vg hs).sub (h.right.vg hs))
lemma size (h : p.va C N) (ht : 0 < t) :
    ‖p.normalized N t‖ ≤ p.zak C := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hw := p.base.pos 1 p.pos
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have hu := ((p.left N).zf t).zbl ((p.right N).zf t) ht
    (by rw [hnorm, Complex.ofReal_re]; linarith) hd h.vbc h.xap
  rw [hnorm, one_mul] at hu
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (mul_pos (p.xd N) ht).le, div_le_iff₀ (mul_pos (p.xd N) ht)]
  refine hu.trans ((mul_le_mul_of_nonneg_left h.diff (by positivity)).trans_eq ?_)
  rw [zak, tiny]
  field_simp
lemma zez (h : p.va C N) (ht : 0 < t) :
    ‖p.wh N t‖ ≤ 10^10 * C^4 * (C * Real.exp (-N)) := by
  rw [wh, norm_sub_rev]
  exact (h.right.wiu h.base (zb.ofReal h.level ht) h.zd).trans
    (mul_le_mul_of_nonneg_left h.ord (by positivity))
lemma xfj (h : p.va C N) (hp : 0 < s.re) (hn : ‖s‖ ≤ 2*s.re)
    (hL : (p.left N).zc (2*(N+C)) s) (hR : (p.right N).zc (2*(N+C)) s)
    (hd : √‖s‖ * d ≤ 1) :
    ‖p.vb N s‖ ≤ za.vc * (2*N)^4 * (√‖s‖ * d)^k *
      (C * Real.exp (-N)) := by
  have hc := h.vr
  have ha := za.vh
  have hd' : 0 < d := by linarith [p.radius]
  refine (hL.zbg hR (by linarith [h.level, h.xc]) hp hn
    h.left h.xaf h.matched hd).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [h.xl]) (by linarith [h.xc]) 4) ha.le)
      (by positivity)) h.diff (za.wac _ _) (by positivity)
lemma xdi (h : p.va C N) (hk : 2 ≤ k) (ht : 0 < t) (hd : √t*d ≤ 1) :
    ‖p.normalized N t‖ ≤ p.xr C * N^4 * (√t)^(k-2) := by
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  have hs := zb.ofReal (show 16 ≤ N+C by linarith [h.xl, h.level]) ht
  have hu := h.xfj hs.pos hs.norm_le (h.left.zv hs)
    (h.xaf.zv hs) (hnorm.symm ▸ hd)
  have hw := p.base.pos 1 p.pos
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (mul_pos (p.xd N) ht).le, div_le_iff₀ (mul_pos (p.xd N) ht)]
  refine hu.trans_eq ?_
  rw [hnorm, mul_pow (√t) d, show (√t)^k = (√t)^(k-2)*t by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, Real.sq_sqrt ht.le], xr, tiny]
  field_simp
lemma xik (h : p.va C N) (ht : 0 < t) :
    ‖p.vb N t‖ ≤ 4 * (10:ℝ)^10 * (2*N)^4 * Real.exp (-t/128) := by
  have hn := h.xl
  have hc := h.vr
  have hs := zb.ofReal (show 16 ≤ N+C by linarith [h.xl, h.level]) ht
  have hu (P : za) (hp : P.wa (N+C)) (hsp : P.zh 1) :
      ‖P.B t‖ ≤ 10^10 * (2*N)^4 * Real.exp (-t/128) * 2 := by
    have h₁ := hp.waj hs zero_le_one hsp
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le, one_pow, mul_one] at h₁
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [h.xc]) 4)
        (by positivity)) (by positivity)) hp.total_le P.xbn.le (by positivity))
  exact (norm_sub_le ((p.left N).B t) ((p.right N).B t)).trans
    ((add_le_add (hu _ h.left h.xib) (hu _ h.xaf h.xgq)).trans_eq (by ring))
lemma zdq (h : p.va C N) (ht : 0 < t) :
    ‖p.normalized N t‖ ≤ p.xu * N^4 * Real.exp (N-t/128) / t := by
  have hw := p.base.pos 1 p.pos
  rw [normalized, norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos (p.xd N) ht).le,
    div_le_iff₀ (mul_pos (p.xd N) ht)]
  refine (h.xik ht).trans_eq ?_
  rw [xu, tiny, Real.exp_sub, Real.exp_neg, neg_div, Real.exp_neg]
  field_simp
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Complex (I)
variable {θ a b y : ℝ} {F : ℂ → ℂ}
lemma zdu {t : ℝ} (ht : t ∈ uIcc 0 y) : |t| ≤ |y| := by
  rcases mem_uIcc.mp ht with ⟨ht,hh⟩|⟨hh,ht⟩
  · exact abs_le_abs_of_nonneg ht hh
  rw [abs_of_nonpos ht]
  exact (neg_le_neg hh).trans (neg_le_abs _)
lemma boundary (hF : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ F z) (R : ℝ) :
    ((∫ x : ℝ in -R..R, F x) - (∫ x : ℝ in -R..R, F (x + y*I))) +
      I * (∫ v : ℝ in 0..y, F (R+v*I)) - I * (∫ v : ℝ in 0..y, F (↑(-R:ℝ)+v*I)) = 0 := by
  let z := ((-R:ℝ) : ℂ)
  let w := (R:ℂ) + y*I
  have hd : DifferentiableOn ℂ F (Complex.re ⁻¹' uIcc z.re w.re ∩ Complex.im ⁻¹' uIcc z.im w.im) := by
    intro v hv
    apply DifferentiableAt.differentiableWithinAt
    exact hF v (zdu (by simpa [z,w] using hv.2))
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w
    (fun p hp => hd p ⟨hp.1,hp.2⟩)
  simpa [z,w,smul_eq_mul] using h
lemma side {g : ℝ → ℝ} (hg : Tendsto (fun R => |g R|) atTop atTop)
    (hb : ∀ z : ℂ, |z.im| ≤ |y| → ‖F z‖ ≤ b * Real.exp (-|z.re|)) :
    Tendsto (fun R : ℝ => ∫ v : ℝ in 0..y, F (↑(g R) + v*I)) atTop (𝓝 0) := by
  apply squeeze_zero_norm
    (a := fun R => (b * Real.exp (-|g R|)) * |y-0|)
  · intro R
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    simpa using hb (↑(g R) + v*I) (by simpa using zdu (uIoc_subset_uIcc hv))
  simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul b).mul_const |y-0|)
lemma wby : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  rw [integral_comp_abs (f:=fun x => Real.exp (-x)),integral_exp_neg_Ioi_zero,mul_one]
lemma zch : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  by_contra h
  exact (by norm_num : (2:ℝ) ≠ 0) (wby.symm.trans (integral_undef h))
lemma zcn {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∀ x : ℝ, ‖g x‖ ≤ b * Real.exp (-|x|)) : Integrable g :=
  (zch.const_mul b).mono' hg.aestronglyMeasurable (ae_of_all _ hb)
lemma whp {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∀ x : ℝ, ‖g x‖ ≤ b * Real.exp (-|x|)) : ‖∫ x, g x‖ ≤ b*2 := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (zcn hg hb).norm (zch.const_mul b) hb).trans ?_)
  rw [integral_const_mul,wby]
lemma horizontal (hF : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ F z)
    (hb : ∀ z : ℂ, |z.im| ≤ |y| → ‖F z‖ ≤ b * Real.exp (-|z.re|)) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x+y*I) := by
  have hi : Integrable (fun x : ℝ => F x) := by
    apply zcn (b:=b)
    · exact continuous_iff_continuousAt.mpr fun x =>
        (hF x (by simp)).continuousAt.comp (f:=Complex.ofReal) Complex.continuous_ofReal.continuousAt
    exact fun x => hb x (by simp)
  have hj : Integrable (fun x : ℝ => F (x+y*I)) := by
    apply zcn (b:=b)
    · exact continuous_iff_continuousAt.mpr fun x =>
        (hF (x+y*I) (by simp)).continuousAt.comp (f:=fun v : ℝ => v+y*I) (by fun_prop)
    exact fun x => by simpa using hb (x+y*I) (by simp)
  have h0 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h1 := intervalIntegral_tendsto_integral hj tendsto_neg_atTop_atBot tendsto_id
  have hp := side (g:=id) tendsto_abs_atTop_atTop hb
  have hn := side (g:=Neg.neg) (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot) hb
  have h := ((h0.sub h1).add (hp.const_mul I)).sub (hn.const_mul I)
  have he := tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
    (Eventually.of_forall (boundary hF))
  simpa [sub_eq_zero] using he
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open scoped FourierTransform
variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}
def xj (ω : ℝ) := Real.exp (-√|ω|)
lemma xbe : Integrable xj := by
  have h : (∫ t, xj t) = 2 * Real.Gamma (1/(1/2)+1) := by
    rw [← integral_exp_neg_rpow (by norm_num : (0:ℝ) < 1/2),
      ← integral_comp_abs (f:=fun t : ℝ => Real.exp (-t^(1/2:ℝ)))]
    simp only [xj,Real.sqrt_eq_rpow]
  by_contra hn
  exact (ne_of_gt (mul_pos (show (0:ℝ)<2 by norm_num)
    (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/(1/2)+1)))) (h.symm.trans (integral_undef hn))
lemma wir (f : ℝ → ℝ) (w : ℝ) :
    𝓕 (fun x => (f x : ℂ)) w = spec f (2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul,spec]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  push_cast
  ring_nf
lemma Small.xcu (h : Small f b) (w : ℝ) :
    ‖𝓕 (fun x => (f x : ℂ)) w‖ ≤ xj w * b := by
  rw [wir]
  have he : 1 ≤ xj w * cost (2*π*w) := by
    rw [xj,cost,← Real.exp_add,Real.one_le_exp_iff]
    have hw : |w| ≤ π * |2*π*w| := by
      rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity),← mul_assoc]
      have hp : 1 ≤ π * (2*π) := by nlinarith [Real.pi_gt_three]
      exact (le_mul_of_one_le_left (abs_nonneg w) hp)
    linarith [Real.sqrt_le_sqrt hw,Real.sqrt_nonneg |w|]
  have hh := mul_le_mul_of_nonneg_left (h.bound (2*π*w))
    (show 0 ≤ xj w from (Real.exp_pos _).le)
  rw [← mul_assoc] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _) he).trans hh
lemma Small.uniform (h : Small f b) (x : ℝ) :
    |f x| ≤ (∫ t, xj t) * b := by
  let u := fun t : ℝ => (f t : ℂ)
  have hm : StronglyMeasurable (𝓕 u) := by
    have hc : Continuous (Function.uncurry
        (fun w v : ℝ => Complex.exp (↑(-2 * π * v * w) * Complex.I) • u v)) := by
      have hu : Continuous u := Complex.continuous_ofReal.comp h.cont
      unfold Function.uncurry
      fun_prop
    rw [show 𝓕 u = _ from funext (Real.fourier_real_eq_integral_exp_smul u)]
    exact hc.stronglyMeasurable.integral_prod_right
  have hi : Integrable (𝓕 u) :=
    (xbe.mul_const b).mono' hm.aestronglyMeasurable (ae_of_all _ h.xcu)
  have he := congrFun (Continuous.fourierInv_fourier_eq
    (show Continuous u from Complex.continuous_ofReal.comp h.cont) h.int.ofReal hi) x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq] at he
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  change ‖u x‖ ≤ _
  rw [←he]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul]
  rw [← integral_mul_const]
  exact integral_mono hi.norm (xbe.mul_const _) h.xcu
theorem inversion : Inversion Small := by
  refine ⟨∫ t, xj t,integral_nonneg fun _ => (Real.exp_pos _).le,?_⟩
  exact fun _ _ _ h x => h.uniform x
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Complex (I)
variable {f g : ℝ → ℝ} {a b c x y A θ ω : ℝ}
def width (A : ℝ) := π / (A + 10 * Real.log A + 4)
lemma vaj (hA : 16 ≤ A) : 0 < width A :=
  div_pos Real.pi_pos (by linarith [Real.log_nonneg (by linarith : 1 ≤ A)])
lemma xbs (A : ℝ) : π / width A = A + 10 * Real.log A + 4 := by
  unfold width
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_ne_zero]
lemma xbd (hA : 16 ≤ A) {z : ℂ} (hz : |z.im| ≤ width A) : zb A (Complex.exp z) := by
  have ht : 0 < A + 10 * Real.log A :=
    by linarith [Real.log_nonneg (by linarith : 1 ≤ A)]
  have hc : 1 - |z.im| ≤ Real.cos z.im := by
    have h := Real.abs_cos_sub_cos_le 0 z.im
    simp only [Real.cos_zero,zero_sub,abs_neg] at h
    linarith [(le_abs_self _).trans h]
  have hw : width A < 1 := by
    apply (div_lt_one (by linarith : 0 < A + 10 * Real.log A + 4)).mpr
    linarith [Real.pi_lt_four]
  refine ⟨hA,?_,?_⟩
  · rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (by linarith)
  rw [Complex.exp_re,Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),
    mul_left_comm (π / _) (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.abs_sin_le_abs.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  have he := (le_div_iff₀ (show 0 < A + 10 * Real.log A + 4 by linarith)).mp hz
  nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le,
    mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg z.im)]
lemma wcj (hθ : 0 < θ) (t : ℝ) :
    2 * √(π * |t|) - θ * |t| ≤ π / θ := by
  apply (le_div_iff₀ hθ).mpr
  have h := sq_nonneg (√π - θ*√|t|)
  rw [Real.sqrt_mul Real.pi_pos.le]
  nlinarith [Real.sq_sqrt Real.pi_pos.le,congrArg (θ^2 * ·) (Real.sq_sqrt (abs_nonneg t))]
lemma vgp (hθ : 0 < θ) (t : ℝ) :
    cost t * Real.exp (-θ*|t|) ≤ Real.exp (π/θ) := by
  rw [cost,← Real.exp_add,neg_mul,← sub_eq_add_neg]
  exact Real.exp_le_exp.mpr (wcj hθ t)
def trans (F : ℂ → ℂ) (ζ : ℂ) :=
  ∫ x : ℝ, Complex.exp (-I*ζ*x) * F (Complex.exp x)
lemma wez (ζ z : ℂ) :
    ‖Complex.exp (-I*ζ*z)‖ =
    Real.exp (ζ.re*z.im) * Real.exp (ζ.im*z.re) := by
  rw [Complex.norm_exp,← Real.exp_add]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im,
    Complex.mul_im]
  congr 1
  ring
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Complex (I)
variable {F : ℂ → ℂ} {A B K a b x y θ : ℝ} {f : ℝ → ℝ} {ζ : ℂ}
structure vm (A K b : ℝ) (F : ℂ → ℂ) : Prop where
  xc : 16 ≤ A
  nn : 0 ≤ b
  zs : ∀ s : ℂ, zb A s → AnalyticAt ℂ F s
  bound : ∀ z : ℂ, |z.im| ≤ width A →
    Real.exp (K * |z.re|) * ‖F (Complex.exp z)‖ ≤ b * Real.exp (-|z.re|)
namespace vm
lemma raw (h : vm A K b F) (hz : |ζ.im| ≤ K)
    {z : ℂ} (ht : |z.im| ≤ width A) :
    ‖Complex.exp (-I*ζ*z) * F (Complex.exp z)‖ ≤
      Real.exp (ζ.re*z.im) * b * Real.exp (-|z.re|) := by
  rw [norm_mul,wez,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (h.bound z ht)
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
lemma line (h : vm A K b F) (hy : |y| ≤ width A) (ζ : ℂ) :
    Continuous (fun x : ℝ =>
      Complex.exp (-I*ζ*(x+y*I)) * F (Complex.exp (x+y*I))) := by
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun x => ?_)
  exact (h.zs _ (xbd h.xc (z:=x+y*I) (by simpa))).continuousAt.comp
    (f:=fun x : ℝ => Complex.exp (x+y*I)) (by fun_prop)
lemma basic (h : vm A K b F) (ζ : ℂ) :
    Continuous (fun x : ℝ => Complex.exp (-I*ζ*x) * F (Complex.exp x)) := by
  simpa using h.line (y:=0) (by simpa using (vaj h.xc).le) ζ
lemma integrable (h : vm A K b F) (hz : |ζ.im| ≤ K) :
    Integrable (fun x : ℝ => Complex.exp (-I*ζ*x) * F (Complex.exp x)) := by
  apply zcn (b:=b) (h.basic ζ)
  intro x
  simpa using h.raw hz (z:=x) (by simpa using (vaj h.xc).le)
lemma wdr (h : vm A K b F) (hz : |ζ.im| < K) :
    AnalyticAt ℂ (trans F) ζ := by
  refine wz (zch.const_mul b)
    (fun z => (h.basic z).aestronglyMeasurable) ?_
  filter_upwards [(Complex.continuous_im.abs.continuousAt (x:=ζ)).eventually
    (gt_mem_nhds hz)] with u hu
  intro x
  refine ⟨by fun_prop,?_⟩
  simpa using h.raw (ζ:=u) (le_of_lt hu) (z:=x) (by simpa using (vaj h.xc).le)
lemma xcv (h : vm A K b F) (hz : |ζ.im| ≤ K)
    (hy : |y| ≤ width A) :
    ‖trans F ζ‖ ≤ Real.exp (ζ.re*y) * b * 2 := by
  let G := fun z => Complex.exp (-I*ζ*z) * F (Complex.exp z)
  have hg : ∀ z : ℂ, |z.im| ≤ |y| → DifferentiableAt ℂ G z := by
    intro z ht
    apply DifferentiableAt.mul (by fun_prop)
    exact (h.zs _ (xbd h.xc (ht.trans hy))).differentiableAt.comp
      (f:=Complex.exp) z (by fun_prop)
  have hm : ∀ z : ℂ, |z.im| ≤ |y| → ‖G z‖ ≤
      Real.exp (|ζ.re| * |y|) * b * Real.exp (-|z.re|) := by
    intro z ht
    refine (h.raw hz (ht.trans hy)).trans ?_
    have hh : ζ.re*z.im ≤ |ζ.re| * |y| :=
      (le_abs_self _).trans (by rw [abs_mul];gcongr)
    gcongr
    exact h.nn
  change ‖∫ x : ℝ, G x‖ ≤ _
  rw [horizontal hg hm]
  apply whp (h.line hy ζ)
  exact fun x => by simpa using h.raw hz (z:=x+y*I) (by simpa)
theorem decay (h : vm A K b F) (hz : |ζ.im| ≤ K) :
    ‖trans F ζ‖ ≤ 2*b * Real.exp (-width A * |ζ.re|) := by
  rcases le_total 0 ζ.re with h0|h0
  · convert h.xcv hz (y:=-width A) (by simp [abs_of_pos (vaj h.xc)])
      using 1
    rw [abs_of_nonneg h0,mul_neg,neg_mul,mul_comm ζ.re]
    ring
  convert h.xcv hz (y:=width A) (by simp [abs_of_pos (vaj h.xc)])
    using 1
  rw [abs_of_nonpos h0,neg_mul_neg,mul_comm ζ.re]
  ring
theorem wb (h : vm A K b F) (hz : |ζ.im| ≤ K) :
    cost ζ.re * ‖trans F ζ‖ ≤ 2*b * Real.exp (A+10*Real.log A+4) := by
  refine (mul_le_mul_of_nonneg_left (h.decay hz) (xm _).le).trans ?_
  rw [mul_left_comm,← xbs]
  exact mul_le_mul_of_nonneg_left (vgp (vaj h.xc) _)
    (mul_nonneg (by norm_num) h.nn)
theorem small (h : vm A K b F) (hk : 0 ≤ K)
    (he : ∀ x : ℝ, F ↑(Real.exp x) = ↑(f x)) :
    Small f (2*b * Real.exp (A+10*Real.log A+4)) := by
  have hi := h.integrable (ζ:=0) (by simpa)
  have hc := h.basic 0
  simp only [mul_zero,zero_mul,Complex.exp_zero,one_mul,← Complex.ofReal_exp,he] at hi hc
  refine ⟨by simpa [Function.comp_def] using Complex.continuous_re.comp hc,by simpa using hi.re,fun ω => ?_⟩
  simpa only [Complex.ofReal_re,trans,← Complex.ofReal_exp,he,spec] using
    h.wb (ζ:=ω) (by simpa)
end vm
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Complex (I)
variable {F : ℂ → ℂ} {A B K a b x y θ : ℝ} {f : ℝ → ℝ} {ζ : ℂ}
lemma vfk {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ δ*L := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hδ, eventually_ge_atTop (0:ℝ)] with L h hL
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hL] at h
  exact (le_abs_self _).trans h
lemma zby (C : ℝ) (h : 0 < C) :
    ∀ᶠ A : ℝ in atTop, A+10*Real.log A+4 ≤ A+C*A := by
  filter_upwards [vfk (show 0 < C/20 by positivity),
    eventually_ge_atTop (8/C)] with A ha hA
  have hh := (div_le_iff₀ h).mp hA
  nlinarith
lemma vgx (x : ℝ) :
    min (Real.exp x) (Real.exp x)⁻¹ = Real.exp (-|x|) := by
  rw [← Real.exp_neg]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,min_eq_right (Real.exp_le_exp.mpr (by linarith))]
  · rw [abs_of_nonpos hx,neg_neg,min_eq_left (Real.exp_le_exp.mpr (by linarith))]
theorem wdn : xal Small := by
  filter_upwards [eventually_ge_atTop (16:ℝ),zby 1 one_pos] with A hA hh
  intro F f b hb ha he ht
  have H : vm A 0 b F := by
    refine ⟨hA,hb,ha,?_⟩
    intro z hz
    simpa only [zero_mul,Real.exp_zero,one_mul,Complex.norm_exp,vgx] using
      ht (Complex.exp z) (xbd hA hz)
  apply (H.small le_rfl he).mono
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  have hp : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
lemma vgz {b C K : ℝ} (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (b*x) ≤ Real.exp ((b+K)*x) := by
  filter_upwards [eventually_ge_atTop (C/K)] with x hx
  rw [add_mul,Real.exp_add,mul_comm (Real.exp (b*x))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [(div_le_iff₀ hK).mp hx,Real.add_one_le_exp (K*x)]
lemma wbc (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.exp (b*x) := by
  simpa using vgz (C:=C) (b:=0) hb
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}
def room (N : ℝ) := N/10^12
lemma xgj (D : ℝ) : ∀ᶠ N : ℝ in atTop, D*N ≤ Real.exp (room N) := by
  filter_upwards [vfk (show (0:ℝ) < 1/(2*10^12) by norm_num),
    wbc D (show (0:ℝ) < 1/(2*10^12) by norm_num),
    eventually_gt_atTop (0:ℝ)] with N h hd hn
  have hu := Real.exp_le_exp.mpr h
  rw [Real.exp_log hn] at hu
  exact (mul_le_mul hd hu hn.le (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,room];ring_nf)
structure xci (C d N : ℝ) : Prop where
  big : 10^30 ≤ N
  level : 16 ≤ C
  offset : C ≤ room N
  dist : 1 ≤ d
  extent : 1000000 * Real.log d ≤ room N
  lim : N+C ≤ Real.exp (room N)
  wq : d+2*(N+C)*d ≤ Real.exp (room N)
  cost : za.vc ≤ Real.exp (room N)
lemma wiv (hc : 16 ≤ C) (hd : 1 ≤ d) : ∀ᶠ N : ℝ in atTop, xci C d N := by
  filter_upwards [eventually_ge_atTop (10^30:ℝ), eventually_ge_atTop (C*10^12),
    eventually_ge_atTop (1000000*Real.log d*10^12), xgj 2, xgj (5*d),
    wbc za.vc (show (0:ℝ) < 1/10^12 by norm_num)]
      with N hn hC hD h1 h2 h3
  have he : N+C ≤ 2*N := by linarith
  refine ⟨hn,hc,by unfold room;linarith,hd,by unfold room;linarith,he.trans h1,?_,?_⟩
  · exact le_trans (by nlinarith) h2
  · rwa [room,div_eq_inv_mul,← one_div]
namespace xci
variable (h : xci C d N)
include h
lemma positive : 0 < N := by linarith [h.big]
lemma xc : 16 ≤ N+C := by linarith [h.positive,h.level]
lemma zal : 10^18 ≤ room N := by unfold room; linarith [h.big]
lemma c_le : C ≤ Real.exp (room N) :=
  h.offset.trans (by linarith [Real.add_one_le_exp (room N)])
lemma denominator : N+C+10*Real.log (N+C)+4 ≤ N+12*room N := by
  have hl : Real.log (N+C) ≤ room N :=
    (Real.log_le_iff_le_exp (by linarith [h.xc] : 0 < N+C)).mpr h.lim
  linarith [h.zal,h.offset]
end xci
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse
variable {A K b L B C X ω : ℝ} {F : ℂ → ℂ}
private lemma zie (hL : 0 < L) (hC : 0 < C) (hX : 0 ≤ X) {θ : ℝ}
    (hθ : 0 < θ) (hw : π/θ ≤ C*L) (hω : X*L^2 ≤ |ω|) :
    3*X/(2*C)*L ≤ θ/2 * |ω| := by
  have h₁ : 3 ≤ C*L*θ := Real.pi_gt_three.le.trans ((div_le_iff₀ hθ).mp hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ θ/2))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*C)]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hX hL.le)]
lemma vm.vfi (h : vm A K b F)
    (hL : 0 < L) (hC : 0 < C) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hB : 2*b ≤ Real.exp (B*L)) (hw : π/width A ≤ C*L) (hω : X*L^2 ≤ |ω|) :
    cost ω * ‖trans F ω‖ ≤ Real.exp ((2*C+B-3*X/(2*C))*L) := by
  have hd := h.decay (ζ:=ω) (by simpa using hK)
  rw [Complex.ofReal_re] at hd
  have ht := vaj h.xc
  have hp : π/(width A/2) ≤ 2*(C*L) := by
    rw [div_div_eq_mul_div,mul_comm π,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have he := (wcj (half_pos ht) ω).trans hp
  have hl := zie hL hC hX ht hw hω
  refine (mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _))) (xm _).le).trans ?_
  rw [cost,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith
end MMSE.Inverse
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}
variable (r : p.va C N) (h : xci C d N)
include r h
lemma xho (hs : zb (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : x ≤ -room N) :
    Real.exp (250001 * |x|) * ‖p.vb N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have hd := Real.log_nonneg h.dist
  have hd' : 0 < d := by linarith [h.dist]
  have hu : √‖s‖*d ≤ Real.exp (x/3) := by
    rw [ht,←Real.exp_half]
    calc
      _ = Real.exp (x/2 + Real.log d) := by rw [Real.exp_add,Real.exp_log hd']
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h.extent,h.zal])
  have hx' : x ≤ 0 := by linarith [h.zal]
  have hv := r.matched.wx hs r.left r.xaf
    (hu.trans (Real.exp_le_one_iff.mpr (by linarith)))
  have hcar := za.vh
  have htop := r.vr
  have hn := r.xl
  have hnn : 0 ≤ √‖s‖*d := by positivity
  have hr := (Real.exp_pos (room N)).le
  have h0 : ‖p.vb N s‖ ≤
      Real.exp (room N) * Real.exp (room N)^4 * Real.exp (x/3)^1000000 *
         (Real.exp (room N) * Real.exp (-N)) := by
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (za.wac _ _) (by positivity)
    gcongr
    · exact h.cost
    · exact h.lim
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonpos hx']
  push_cast
  unfold room at *
  linarith only [hx,hx',hn]
lemma xhf (hs : zb (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : |x| ≤ room N) :
    Real.exp (250001 * |x|) * ‖p.vb N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have hd : 0 ≤ d := by linarith [h.dist]
  have hv := (r.left.zv hs).zbl (r.xaf.zv hs)
    hs.pos hs.norm_le hd r.vbc r.xap
  have ht' := r.vr
  have hn := r.xl
  have he : 2 ≤ Real.exp (room N) := by linarith [Real.add_one_le_exp (room N),h.zal]
  have h0 : ‖p.vb N s‖ ≤
      Real.exp (room N) * Real.exp (room N) * Real.exp (room N)^2 *
         (Real.exp (room N) * Real.exp (-N)) := by
    rw [ht] at hv
    refine hv.trans ?_
    apply mul_le_mul _ (r.diff.trans (mul_le_mul_of_nonneg_right h.c_le (Real.exp_pos _).le))
      (za.wac _ _) (by positivity)
    gcongr
    · exact (le_abs_self x).trans hx
    · exact h.wq
  apply (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  unfold room at *
  linarith only [hx,hn]
lemma wgy (hs : zb (N+C) s) (ht : ‖s‖ = Real.exp x)
    (hx : room N ≤ x) :
    Real.exp (250001 * |x|) * ‖p.vb N s‖ ≤
      Real.exp (-N+N/200000) * Real.exp (-|x|) := by
  have h0 : 10^18 ≤ x := h.zal.trans hx
  have hx0 : 0 ≤ x := by linarith
  have hcost : (4:ℝ)*10^10 ≤ Real.exp (room N) := by
    linarith [Real.add_one_le_exp (room N), h.zal]
  have hu := r.left.waj hs zero_le_one r.xib
  have hv := r.xaf.waj hs zero_le_one r.xgq
  have hh : ‖p.vb N s‖ ≤
      Real.exp (room N) * Real.exp (room N)^4 * Real.exp (-Real.exp x / 128) := by
    refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
    rw [ht,one_pow,mul_one,←mul_add]
    have ht' : (p.left N).total + (p.right N).total ≤ 4 :=
      by linarith [r.left.total_le,r.right.total_le]
    refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
    rw [mul_comm _ (4:ℝ),←mul_assoc,←mul_assoc]
    have ha : 0 ≤ N+C := by linarith [h.xc]
    gcongr
    exact h.lim
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  simp only [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,abs_of_nonneg hx0]
  push_cast
  have hq : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have he := pow_le_pow_left₀ (by positivity) hq 2
  rw [sq (Real.exp _),←Real.exp_add,add_halves] at he
  unfold room at *
  nlinarith only [he,hx,mul_le_mul_of_nonneg_right h0 hx0,hx0]
theorem wdc : vm (N+C) 250001 (Real.exp (-N+N/200000)) (p.vb N) := by
  refine ⟨h.xc,(Real.exp_pos _).le,
    fun _ hs => (r.left.vg hs).sub (r.xaf.vg hs),?_⟩
  intro z hz
  have hs := xbd h.xc hz
  rcases le_total z.re (-room N) with hn|hn
  · exact xho r h hs (Complex.norm_exp z) hn
  rcases le_total z.re (room N) with ht|ht
  · exact xhf r h hs (Complex.norm_exp z) (abs_le.mpr ⟨hn,ht⟩)
  exact wgy r h hs (Complex.norm_exp z) ht
lemma whx : Small (p.diff N) (Real.exp (N/50000)) := by
  have he (x : ℝ) : p.vb N ↑(Real.exp x) = (p.diff N x : ℂ) := by
    simp only [vb,Complex.ofReal_exp,diff,za.vem,Complex.ofReal_sub]
  refine ((wdc r h).small (by norm_num) he).mono ?_
  have ht : 2 ≤ Real.exp (room N) := by linarith [h.zal,Real.add_one_le_exp (room N)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have he' := h.denominator
  unfold room at *
  linarith only [he',r.xl]
omit r h in
lemma vcj (p : Pattern 1000000 d) (N : ℝ) :
    p.score N = trans (p.vb N) := by
  funext ζ
  simp only [trans,score,vb,za.vem,diff,Complex.ofReal_sub]
lemma zik (hL : 1 ≤ L) (hN : N ≤ 500*L) (ω : ℝ) (hω : 4000000*L^2 ≤ |ω|) :
    cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L) := by
  rw [vcj]
  have hi : 2*Real.exp (-N+N/200000) ≤ Real.exp (0*L) := by
    have hu : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [h.big]
  have hw : π/width (N+C) ≤ 520*L := by
    rw [xbs]
    have ha := h.denominator
    unfold room at ha
    linarith
  refine ((wdc r h).vfi (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hi hw hω).trans ?_
  rw [Real.exp_le_exp]
  linarith
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
variable {d C N L x : ℝ} {p : Pattern 1000000 d} {s : ℂ}
theorem zaw (p : Pattern 1000000 d) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, p.va C N ∧ xci C d N := by
  obtain ⟨C,hc,h⟩ := p.xt
  exact ⟨C,h.and (wiv hc p.radius)⟩
theorem wfb (p : Pattern 1000000 d) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ := by
  obtain ⟨C,hC⟩ := p.zaw
  filter_upwards [hC] with N hn ζ hz
  rw [vcj]
  exact (wdc hn.1 hn.2).wdr (by linarith)
theorem vcz (p : Pattern 1000000 d) :
    ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000)) := by
  obtain ⟨C,hC⟩ := p.zaw
  exact hC.mono fun _ hn => whx hn.1 hn.2
theorem wgt (p : Pattern 1000000 d) :
    ∃ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, H ≤ N → N ≤ 500*L →
      ∀ ω : ℝ, 4000000*L^2 ≤ |ω| → cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L) := by
  obtain ⟨C,hC⟩ := p.zaw
  obtain ⟨H,hH⟩ := eventually_atTop.1 hC
  refine ⟨H,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL N hn ht
  exact zik (hH N hn).1 (hH N hn).2 hL ht
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse.wk
variable {P Q : za} {L x : ℝ} {z : ℂ}
def residual (P Q : za) (s : ℂ) := P.B s - Q.B s
lemma xfw (P Q : za) (ω : ℝ) :
    trans (residual P Q) ω = spec (P.xb-Q.xb) ω := by
  simp only [trans,residual,spec,za.vem,Pi.sub_apply,Complex.ofReal_sub]
private lemma polynomial (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, 4*c*(5*L)^4 ≤ Real.exp (5*L) := by
  filter_upwards [wbc (4*c*5^4) one_pos,eventually_ge_atTop (0:ℝ)] with L hc hL
  rw [one_mul] at hc
  have he : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ = 4*c*5^4 * L^4 := by ring
    _ ≤ Real.exp L * (Real.exp L)^4 := mul_le_mul hc
      (pow_le_pow_left₀ hL he 4) (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; norm_num; ring_nf
private lemma low (h : wk 1000000 L P Q) (hL : 1 ≤ L)
    (hc : 4*za.vc*(5*L)^4 ≤ Real.exp (5*L))
    (hs : zb (5*L) (Complex.exp z)) (hx : z.re ≤ -2*L/3000) :
    Real.exp (100001*|z.re|) * ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (99*L) * Real.exp (-|z.re|) := by
  have hr : √‖Complex.exp z‖ * Real.exp (L/3000) = Real.exp (z.re/2 + L/3000) := by
    rw [Complex.norm_exp,← Real.exp_half,Real.exp_add]
  have hd : √‖Complex.exp z‖ * Real.exp (L/3000) ≤ 1 := by
    rw [hr,Real.exp_le_one_iff]; linarith
  have hv : P.variation Q ≤ 4 := by
    linarith [P.zas Q,h.left.total_le,h.right.total_le]
  have he := h.matched.wx hs h.left h.right hd
  rw [hr,← Real.exp_nat_mul] at he
  have hc' := za.vh
  have hm : ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (5*L) * Real.exp (1000000*(z.re/2+L/3000)) := by
    refine he.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
    convert mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (1000000*(z.re/2+L/3000))) using 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,abs_of_nonpos (by linarith : z.re ≤ 0)]
  linarith
private lemma vij (x : ℝ) : 100002*x - Real.exp x / 128 ≤ 128 * 100002^2 := by
  rcases le_total x 0 with hx|hx
  · linarith [Real.exp_pos x]
  have he : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have hs : x^2/4 ≤ Real.exp x := by
    rw [show x^2/4 = x/2*(x/2) by ring]
    exact (mul_le_mul he he (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add,add_halves])
  nlinarith [sq_nonneg (x-256*100002)]
private lemma high (h : wk 1000000 L P Q) (hL : 128*100002^2 ≤ L)
    (hc : 4*10^10*(5*L)^4 ≤ Real.exp (5*L))
    (hs : zb (5*L) (Complex.exp z)) (hx : -2*L/3000 ≤ z.re) :
    Real.exp (100001*|z.re|) * ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (99*L) * Real.exp (-|z.re|) := by
  have he := (norm_sub_le _ _).trans (add_le_add
    (h.left.waj hs (Real.exp_nonneg _) h.xhy)
    (h.right.waj hs (Real.exp_nonneg _) h.zic))
  rw [← mul_add,Complex.norm_exp,sq,neg_mul,← Real.exp_add,← Real.exp_add,
    show z.re + (-L/3000 + -L/3000) = z.re-2*L/3000 by ring] at he
  have hv : P.total + Q.total ≤ 4 := by linarith [h.left.total_le,h.right.total_le]
  have hm : ‖residual P Q (Complex.exp z)‖ ≤
      Real.exp (5*L) * Real.exp (-Real.exp (z.re-2*L/3000)/128) := by
    refine he.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
    convert mul_le_mul_of_nonneg_right hc (Real.exp_nonneg
      (-Real.exp (z.re-2*L/3000)/128)) using 1
    ring
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rcases le_total z.re 0 with hy|hy
  · rw [abs_of_nonpos hy]
    linarith [Real.exp_pos (z.re-2*L/3000)]
  rw [abs_of_nonneg hy]
  linarith [vij (z.re-2*L/3000)]
lemma xj :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk 1000000 L P Q →
      vm (5*L) 100001 (Real.exp (99*L)) (residual P Q) := by
  filter_upwards [eventually_ge_atTop (128*100002^2),polynomial za.vc,
    polynomial (10^10)] with L hL hc hs P Q h
  have ha : 16 ≤ 5*L := by linarith
  refine ⟨ha,Real.exp_nonneg _,fun s h' =>
    (h.left.vg h').sub (h.right.vg h'),?_⟩
  intro z hz
  have ht := xbd ha hz
  rcases le_total z.re (-2*L/3000) with hx|hx
  · exact h.low (by linarith) hc ht hx
  exact h.high hL hs ht hx
end MMSE.Inverse.wk
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace MMSE.Inverse
theorem vfa :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk 1000000 L P Q →
      ∃ G : ℂ → ℂ, (∀ ω : ℝ, G ω = spec (P.xb-Q.xb) ω) ∧
        (∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)) ∧
        (∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)) := by
  have ht : Tendsto (fun L : ℝ => 5*L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [wk.xj,eventually_ge_atTop (1:ℝ),
    ht.eventually (zby (1/5) (by norm_num))] with L he hL hw P Q h
  have hb : 2*Real.exp (99*L) ≤ Real.exp (100*L) := by
    have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [show 100*L = L + 99*L by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
  have H := he P Q h
  refine ⟨trans (wk.residual P Q),wk.xfw P Q,?_,?_⟩
  · intro ζ hz
    have hz' : |ζ.im| < 100001 := by linarith
    refine ⟨H.wdr hz', (H.decay hz'.le).trans ?_⟩
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (vaj H.xc).le)
        (abs_nonneg _)))).trans hb
  · intro ω hω
    have hw' : π / width (5*L) ≤ 6*L := by rw [xbs]; linarith
    refine (H.vfi (by linarith) (by norm_num : (0:ℝ) < 6)
      (by norm_num : (0:ℝ) ≤ 30000) (by norm_num) hb hw' hω).trans ?_
    rw [Real.exp_le_exp]
    linarith
end MMSE.Inverse
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Complex (I)
def zbw {m : ℕ} {d : ℝ} (p : Pattern m d) (H L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (N t : Fin n → ℝ) (w : Fin n → ℂ),
    (n:ℝ) ≤ Real.exp (L/100) ∧ (∀ i, H ≤ N i ∧ N i ≤ 500*L) ∧
    (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L) ∧
    ∀ ω : ℝ, cost ω * ‖spec f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ Real.exp (-2200*L)
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
def Fits (p : Pattern m d) (H L : ℝ) (f : ℝ → ℂ) (A B E : ℝ) : Prop :=
  ∃ (n : ℕ) (N t : Fin n → ℝ) (w : Fin n → ℂ),
    (n:ℝ) ≤ A ∧ (∀ i, H ≤ N i ∧ N i ≤ 500*L) ∧
    (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ B ∧
    ∀ ω : ℝ, cost ω * ‖f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ E
namespace Fits
lemma mono (h : Fits p H L f A B E)
    (hH : H' ≤ H) (hA : A ≤ A') (hB : B ≤ B') (hE : E ≤ E') :
    Fits p H' L f A' B' E' := by
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h
  exact ⟨n,N,t,w,hn.trans hA,fun i => ⟨hH.trans (hN i).1,(hN i).2⟩,
    ht,hw.trans hB,fun x => (he x).trans hE⟩
lemma vai (h : Fits p H L f A B E) (hd : ∀ ω, cost ω * ‖g ω - f ω‖ ≤ D) :
    Fits p H L g A B (D+E) := by
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h
  refine ⟨n,N,t,w,hn,hN,ht,hw,fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (f x) _)
    (xm x).le).trans ?_
  rw [mul_add]
  exact add_le_add (hd x) (he x)
lemma of_fintype {ι : Type*} [Fintype ι] (N t : ι → ℝ) (w : ι → ℂ)
    (hn : (Fintype.card ι : ℝ) ≤ A) (hN : ∀ i, H ≤ N i ∧ N i ≤ 500*L)
    (ht : ∀ i, |t i| ≤ L/10) (hw : (∑ i, ‖w i‖) ≤ B)
    (he : ∀ ω : ℝ, cost ω * ‖f ω -
      ∑ i, (w i * Complex.exp (-I*t i*ω)) * p.score (N i) ω‖ ≤ E) :
    Fits p H L f A B E := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,N ∘ e,t ∘ e,w ∘ e,hn,fun i => hN _,fun i => ht _,?_,?_⟩
  · exact (e.sum_comp (fun i => ‖w i‖)).trans_le hw
  · intro x
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i => (w i * Complex.exp (-I*t i*x)) * p.score (N i) x)]
    exact he x
private lemma wcx {b : ℝ} {v : Fin n → ℝ} (h : ∀ i, v i ≤ b) :
    (∑ i, v i) ≤ n*b := by
  simpa using Finset.sum_le_card_nsmul Finset.univ v b (fun i _ => h i)
lemma sum {F : Fin n → ℝ → ℂ} (h : ∀ i, Fits p H L (F i) A B E) :
    Fits p H L (fun x => ∑ i, F i x) (n*A) (n*B) (n*E) := by
  classical
  unfold Fits at h
  choose k N t w hs using h
  refine of_fintype (ι:=Σ i, Fin (k i)) (fun i => N i.1 i.2)
    (fun i => t i.1 i.2) (fun i => w i.1 i.2) ?_
    (fun i => (hs i.1).2.1 i.2) (fun i => (hs i.1).2.2.1 i.2) ?_ ?_
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Nat.cast_sum]
    exact wcx fun i => (hs i).1
  · rw [Fintype.sum_sigma]
    exact wcx fun i => (hs i).2.2.2.1
  · intro x
    rw [Fintype.sum_sigma,← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (xm x).le).trans ?_
    rw [Finset.mul_sum]
    exact wcx fun i => (hs i).2.2.2.2 x
lemma add (hf : Fits p H L f A B E) (hg : Fits p H L g A B E) :
    Fits p H L (fun x => f x + g x) (2*A) (2*B) (2*E) := by
  let F : Fin 2 → ℝ → ℂ := fun i => if i = 0 then f else g
  have h (i : Fin 2) : Fits p H L (F i) A B E := by
    unfold F
    split
    · exact hf
    · exact hg
  simpa [Fin.sum_univ_two,F] using sum h
end Fits
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
structure wc (L j : ℝ) (χ : ℂ → ℂ) : Prop where
  center : |j| ≤ 61000*L^2
  zs : ∀ z, AnalyticAt ℂ χ z
  real : ∀ ω : ℝ, ‖χ ω‖ ≤ 1
  rect : ∀ z : ℂ, |z.im| ≤ 100000 → ‖χ z‖ ≤ Real.exp (2100*L)
  edge : ∀ z : ℂ, |z.im| ≤ 100000 → 199998 ≤ |z.re-j| →
    ‖χ z‖ ≤ Real.exp (-5800*L)
namespace Pattern
variable {k : ℕ} {d : ℝ}
structure vj (p : Pattern k d) (H L j N : ℝ) (a : ℂ → ℂ) : Prop where
  level : H ≤ N
  cap : N ≤ 500*L
  zs : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → AnalyticAt ℂ a z
  bound : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
    ‖a z‖ ≤ cost j * Real.exp (L/100)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace GaussianWindow
variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}
def density (b x t : ℝ) := √b / √(2*π) * gk b t x
def kernel (b : ℝ) (z : ℂ) (t : ℝ) :=
  ((√b / √(2*π) : ℝ) : ℂ) * Complex.exp (-((b:ℂ)*((t:ℂ)-z)^2/2))
def cell (b j : ℝ) (z : ℂ) := ∫ t in j..(j+1), kernel b z t
lemma density_nonneg (b x t : ℝ) : 0 ≤ density b x t :=
  mul_nonneg (by positivity) (xf _ _ _).le
lemma vas (hb : 0 < b) (x : ℝ) : Integrable (density b x) :=
  (zj hb x).const_mul _
lemma wbt (hb : 0 < b) (x : ℝ) : (∫ t, density b x t) = 1 := by
  unfold density
  rw [integral_const_mul,vaa hb]
  field_simp
lemma vap (hb : 0 < b) (x : ℝ) (S : Set ℝ) :
    (∫ t in S, density b x t) ≤ 1 := by
  rw [← wbt hb x]
  exact setIntegral_le_integral (vas hb x)
    (ae_of_all _ (density_nonneg _ _))
lemma xbk (b x t : ℝ) : kernel b x t = (density b x t : ℂ) := by
  simp [kernel,density,gk]
lemma vao (b : ℝ) (z : ℂ) (t : ℝ) :
    ‖kernel b z t‖ =
      √b / √(2*π) * Real.exp (b/2*(z.im^2-(t-z.re)^2)) := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_exp]
  congr 2
  simp only [Complex.neg_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im, zero_mul,sub_zero,pow_two,Complex.sub_re,Complex.sub_im]
  ring
lemma zn (b : ℝ) (z : ℂ) : Continuous (kernel b z) := by
  unfold kernel
  fun_prop
lemma zfx (hb : 0 < b) (j : ℝ) (z : ℂ) : AnalyticAt ℂ (cell b j) z := by
  have he : cell b j = fun z => ∫ t in Ioc j (j+1), kernel b z t := by
    ext1 z
    exact intervalIntegral.integral_of_le (by linarith)
  rw [he]
  let M := √b / √(2*π) * Real.exp (b/2*(z.im^2+1))
  have hi : IntegrableOn (fun _ : ℝ => M) (Ioc j (j+1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine wz (F:=kernel b) hi
    (fun s => (zn b s).aestronglyMeasurable) ?_
  have hc : Continuous (fun s : ℂ => s.im^2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (show z.im^2 < z.im^2 + 1 by linarith))] with s hs
  intro t
  refine ⟨by unfold kernel; fun_prop,?_⟩
  rw [vao]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [sq_nonneg (t-s.re)]) (by positivity))) (by positivity)
lemma xdb (hc : ∀ t ∈ Icc j (j+1), ‖kernel b z t‖ ≤ R) : ‖cell b j z‖ ≤ R := by
  have h : ∀ t ∈ uIoc j (j+1), ‖kernel b z t‖ ≤ R := by
    rw [uIoc_of_le (by linarith)]
    exact fun t ht => hc t (Ioc_subset_Icc_self ht)
  simpa [cell] using intervalIntegral.norm_integral_le_of_norm_le_const h
lemma vht (hb : 0 < b) (j x : ℝ) : ‖cell b j x‖ ≤ 1 := by
  unfold cell
  simp_rw [xbk]
  rw [intervalIntegral.integral_ofReal,Complex.norm_real,intervalIntegral.integral_of_le
    (by linarith),Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      (fun t _ => density_nonneg b x t))]
  exact vap hb x _
end GaussianWindow
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace GaussianWindow
variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}
def precision (L : ℝ) := L / 2500000
lemma zao (hL : 0 < L) : 0 < precision L := by unfold precision; positivity
lemma xge (hL : 1 ≤ L) : √(precision L) / √(2*π) ≤ Real.exp (100*L) := by
  have hd : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  refine (div_le_self (Real.sqrt_nonneg _) hd).trans (le_trans (b:=L) ?_ ?_)
  · refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
    unfold precision
    nlinarith
  · linarith [Real.add_one_le_exp (100*L)]
lemma xiq (hL : 1 ≤ L) (hi : |z.im| ≤ 100000) (j : ℝ) :
    ‖cell (precision L) j z‖ ≤ Real.exp (2100*L) := by
  have him : z.im^2 ≤ 100000^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  refine xdb fun t _ => ?_
  rw [vao]
  refine (mul_le_mul_of_nonneg_right (xge hL) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  have hu := mul_le_mul_of_nonneg_left
    (show z.im^2 - (t-z.re)^2 ≤ 100000^2 by linarith [sq_nonneg (t-z.re)])
    (show 0 ≤ L by linarith)
  linarith
lemma edge_le (hL : 1 ≤ L) (hi : |z.im| ≤ 100000) (hr : 199998 ≤ |z.re-j|) :
    ‖cell (precision L) j z‖ ≤ Real.exp (-5800*L) := by
  have him : z.im^2 ≤ 100000^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  refine xdb fun t ht => ?_
  have ht' : |t-j| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htr : 199997 ≤ |t-z.re| := by
    have hu := abs_sub_le z.re t j
    rw [abs_sub_comm z.re t] at hu
    linarith
  have hr' : 199997^2 ≤ (t-z.re)^2 := by
    rw [← sq_abs (t-z.re)]
    exact pow_le_pow_left₀ (by norm_num) htr 2
  rw [vao]
  refine (mul_le_mul_of_nonneg_right (xge hL) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  have hu := mul_le_mul_of_nonneg_left
    (show z.im^2 - (t-z.re)^2 ≤ 100000^2 - 199997^2 by linarith)
    (show 0 ≤ L by linarith)
  linarith
theorem wgx (hL : 1 ≤ L) (hj : |j| ≤ 61000*L^2) :
    wc L j (cell (precision L) j) :=
  ⟨hj, zfx (zao (by linarith)) j,
    vht (zao (by linarith)) j,fun _ hi => xiq hL hi j,
    fun _ hi hr => edge_le hL hi hr⟩
end GaussianWindow
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace GaussianWindow
variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}
lemma wcz (b x t : ℝ) :
    density b x t = 2 * Real.exp (-(3/8)*b*(t-x)^2) * density (b/4) x t := by
  have he : √(b/4) = √b / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_eq_rpow]
    norm_num
  have hg : gk b t x = Real.exp (-(3/8)*b*(t-x)^2) * gk (b/4) t x := by
    unfold gk
    rw [← Real.exp_add]
    congr 1
    ring
  rw [density,density,he,hg]
  ring
lemma vgc (hL : 1 ≤ L) (ht : 200000 ≤ |t-x|) :
    density (precision L) x t ≤ Real.exp (-3000*L) * density (precision L/4) x t := by
  have htd : 200000^2 ≤ (t-x)^2 := by
    rw [← sq_abs (t-x)]
    exact pow_le_pow_left₀ (by norm_num) ht 2
  rw [wcz]
  refine mul_le_mul_of_nonneg_right ?_ (density_nonneg _ _ _)
  have he : 2 ≤ Real.exp (3000*L) := by linarith [Real.add_one_le_exp (3000*L)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold precision
  linarith [mul_le_mul_of_nonneg_left htd (show 0 ≤ L by linarith)]
lemma zen (hL : 1 ≤ L) (hs : MeasurableSet S)
    (ht : ∀ t ∈ Sᶜ, 200000 ≤ |t-x|) :
    1 - (∫ t in S, density (precision L) x t) ≤ Real.exp (-3000*L) := by
  have hb := zao (show 0 < L by linarith)
  have hb' := div_pos hb (by norm_num : (0:ℝ)<4)
  have hi := vas hb x
  have hj := (vas hb' x).const_mul (Real.exp (-3000*L))
  have he := integral_add_compl hs hi
  rw [wbt hb x] at he
  have hu := setIntegral_mono_on hi.integrableOn hj.integrableOn hs.compl
    (fun t hm => vgc hL (ht t hm))
  rw [integral_const_mul] at hu
  exact (le_of_eq (by linarith :
    1 - (∫ t in S, density (precision L) x t) =
      ∫ t in Sᶜ, density (precision L) x t)).trans
    (hu.trans (mul_le_of_le_one_right (Real.exp_pos _).le (vap hb' x _)))
lemma wdx (hL : 3 ≤ L) (hR : 60000*L^2 ≤ R) (hx : |x| ≤ 30000*L^2) :
    1 - (∫ t in Ioc (-R) R, density (precision L) x t) ≤ Real.exp (-3000*L) := by
  refine zen (by linarith) measurableSet_Ioc fun t ht => ?_
  have ht' : R ≤ |t| := by
    by_contra! hn
    exact ht ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  have hu := abs_add_le (t-x) x
  rw [sub_add_cancel] at hu
  nlinarith
end GaussianWindow
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace GaussianWindow
variable {L b x y j t R : ℝ} {z : ℂ} {S : Set ℝ} {n : ℕ}
def center (n : ℕ) (i : Fin (2*n)) := (i.val:ℝ) - n
lemma wht (n : ℕ) (i : Fin (2*n)) : |center n i| ≤ (n:ℝ) := by
  have hi : (i.val:ℝ) < 2*(n:ℝ) := by exact_mod_cast i.isLt
  unfold center
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩
lemma wfq (n : ℕ) (b : ℝ) (z : ℂ) :
    (∑ i : Fin (2*n), cell b (center n i) z) =
      ∫ t in Ioc (-(n:ℝ)) n, kernel b z t := by
  let a := fun i : ℕ => (i:ℝ)-n
  have ha (i : ℕ) : a (i+1) = a i + 1 := by unfold a; push_cast; ring
  have hs := intervalIntegral.sum_integral_adjacent_intervals (n:=2*n)
    (f:=kernel b z) (μ:=volume) (a:=a)
    (fun _ _ => (zn b z).intervalIntegrable _ _)
  rw [show a 0 = -(n:ℝ) by simp [a],show a (2*n) = (n:ℝ) by unfold a; push_cast; ring,
    intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])] at hs
  simp_rw [ha] at hs
  exact (Fin.sum_univ_eq_sum_range (fun i => cell b (a i) z) (2*n)).trans hs
lemma xfc (n : ℕ) (b x : ℝ) :
    (∑ i : Fin (2*n), cell b (center n i) x) =
      ((∫ t in Ioc (-(n:ℝ)) n, density b x t : ℝ) : ℂ) := by
  rw [wfq]
  simp_rw [xbk]
  exact integral_ofReal
lemma vic (hb : 0 < b) (n : ℕ) (x : ℝ) :
    ‖∑ i : Fin (2*n), cell b (center n i) x‖ ≤ 1 := by
  rw [xfc,Complex.norm_real,Real.norm_of_nonneg
    (setIntegral_nonneg measurableSet_Ioc (fun _ _ => density_nonneg _ _ _))]
  exact vap hb x _
lemma zfr (hL : 3 ≤ L) (hn : 60000*L^2 ≤ (n:ℝ)) (hx : |x| ≤ 30000*L^2) :
    ‖1 - ∑ i : Fin (2*n), cell (precision L) (center n i) x‖ ≤ Real.exp (-3000*L) := by
  have hb := zao (show 0 < L by linarith)
  rw [xfc,← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (vap hb x _))]
  exact wdx hL hn hx
end GaussianWindow
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Mellin
variable {h : ℝ}
def vv (N t z : ℝ) : ℝ :=
  gk 1 z 0 * Real.tanh (√t*z)^2 / (1 + Real.exp (t/2 - level N (√t*z)))
lemma wge (N : ℝ) (ht : 0 < t) (z : ℝ) :
    vf N t (√t*z) = (vv N t z : ℂ) := by
  have he : Complex.exp (-((√t*z : ℝ) : ℂ)^2 / (2*(t : ℂ))) = (gk 1 z 0 : ℂ) := by
    rw [gk, Complex.ofReal_exp, ← Complex.ofReal_pow]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht.le]
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
    ring
  rw [vf, he, den, vv]
  push_cast
  rfl
lemma vha (N t z : ℝ) : ‖vv N t z‖ ≤ gk 1 z 0 := by
  have hp := xf 1 z 0
  have ht : Real.tanh (√t*z)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀
      (abs_nonneg _) (xds (√t*z)) 2
  rw [vv, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right (Real.exp_pos _).le)) hp.le
private lemma zhg (hu : 0 < u) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ => Real.tanh (√(N*u)*x)^2) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun N : ℝ => |√(N*u)*x|) atTop atTop := by
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const hu)).atTop_mul_const
      (abs_pos.mpr hx)
  have h₂ : Tendsto (fun N : ℝ => Real.cosh (√(N*u)*x)) atTop atTop := by
    apply tendsto_atTop_mono _ ((Real.tendsto_exp_atTop.comp h₁).atTop_div_const
      (show (0 : ℝ) < 2 by norm_num))
    intro N
    simp only [Function.comp_apply]
    rw [← Real.cosh_abs, Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) zero_le_two
  have h₃ := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h₂.inv_tendsto_atTop.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun N => ?_)
  simp only [Pi.inv_apply, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (√(N*u)*x)
  field_simp
  linarith only [Real.cosh_sq_sub_sinh_sq (√(N*u)*x)]
private lemma xgf (hu : u < 2*h) (x : ℝ) :
    Tendsto (fun N : ℝ => N*u/2 - level (h*N) (√(N*u)*x)) atTop atBot := by
  refine tendsto_atBot_mono ?_ (tendsto_id.atTop_mul_const_of_neg
    (show u/2-h < 0 by linarith))
  intro N
  simp only [id_eq]
  linarith only [wbs (h*N) (√(N*u)*x)]
private lemma zfy (hu : 2*h < u) (x : ℝ) :
    Tendsto (fun N : ℝ => N*u/2 - level (h*N) (√(N*u)*x)) atTop atTop := by
  let c := u/2-h
  let b := √u*|x|
  have hc : 0 < c := by unfold c; linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left _ (-(b^2/(2*c)))
    (tendsto_id.atTop_mul_const (half_pos hc)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have h₁ : |√(N*u)*x| ≤ N*c/2 + b^2/(2*c) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hN, mul_assoc]
    change √N*b ≤ _
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (c*√N-b)
    rw [sub_sq, mul_pow, Real.sq_sqrt hN] at hs
    linarith
  have h₂ := wgp (h*N) (√(N*u)*x)
  change -(b^2/(2*c)) + N * (c/2) ≤ _
  linarith only [h₁, h₂, show N*c = N*(u/2-h) by rfl]
private lemma wgr (hu : 0 < u) (hne : u ≠ 2*h) (hx : x ≠ 0) :
    Tendsto (fun N : ℝ => vv (h*N) (N*u) x) atTop
      (𝓝 (gk 1 x 0 * if u < 2*h then 1 else 0)) := by
  have ht := (zhg hu hx).const_mul (gk 1 x 0)
  rw [mul_one] at ht
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have he := (Real.tendsto_exp_atBot.comp (xgf hlt x)).const_add 1
    rw [add_zero] at he
    rw [if_pos hlt, mul_one]
    have h2 := ht.div he one_ne_zero; rw [div_one] at h2; exact h2
  · rw [if_neg hgt.not_gt, mul_zero]
    exact ht.div_atTop (tendsto_atTop_add_const_left _ 1
      (Real.tendsto_exp_atTop.comp (zfy hgt x)))
theorem zcq (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ => ∫ z, vv (h*N) (N*u) z) atTop
      (𝓝 (√(2*π) * if u < 2*h then 1 else 0)) := by
  have hz0 : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  have he : (∫ z : ℝ, gk 1 z 0 * if u < 2*h then 1 else 0) =
      √(2*π) * if u < 2*h then 1 else 0 := by
    rw [integral_mul_const, vaa zero_lt_one, Real.sqrt_one, div_one]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => gk 1 z 0)
    (Eventually.of_forall fun N => ?_)
    (Eventually.of_forall fun N => ae_of_all _ (vha (h*N) (N*u)))
    (zj zero_lt_one 0) (hz0.mono fun _ hz => wgr hu hne hz)
  apply Measurable.aestronglyMeasurable
  unfold vv level gk
  simp_rw [Real.tanh_eq]
  fun_prop
end Mellin
namespace Pattern
open Mellin
variable (p : Pattern k d)
lemma xgz (N : ℝ) (ht : 0 < t) :
    p.vi N t / ((tiny p.base N * t : ℝ) : ℂ) =
      (((∫ z : ℝ, vv N t z) / √(2*π) : ℝ) : ℂ) := by
  have hrt := Real.sqrt_pos.mpr ht
  have he : (∫ z : ℝ, vf N t z) = (√t : ℂ) *
      ((∫ x : ℝ, vv N t x : ℝ) : ℂ) := by
    have h : (∫ z : ℝ, vf N t z) =
        (√t : ℂ) * ∫ x : ℝ, vf N t (√t*x) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hrt)]
      erw [Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hrt.ne')]
    simp_rw [h, wge N ht]
    erw [integral_complex_ofReal]
  rw [vi, zdv, he,
    show ((t : ℂ) ^ (1/2 : ℂ)) = (√t : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]; norm_num,
    ← mul_assoc (√t : ℂ), ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le,
    Complex.ofReal_div, Complex.ofReal_mul]
  have hq := Complex.ofReal_ne_zero.mpr (p.xd N).ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
def gate (h u : ℝ) : ℂ := if u < 2*h then 1 else 0
theorem zdl {h : ℝ} (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ =>
      p.vi (h*N) ((N*u : ℝ) : ℂ) / ((tiny p.base (h*N) * (N*u) : ℝ) : ℂ))
      atTop (𝓝 (gate h u)) := by
  have ht := (zcq hu hne).div_const (√(2*π))
  rw [mul_comm (√(2*π)), mul_div_cancel_right₀ _ (by positivity)] at ht
  have he := (Complex.continuous_ofReal.tendsto _).comp ht
  have hq : ((if u < 2*h then 1 else 0 : ℝ) : ℂ) = gate h u := by
    unfold gate
    split <;> simp
  rw [hq] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (p.xgz _ (mul_pos hN hu)).symm
variable {p}
private lemma vfv (h : p.va C N) (ht : 0 < t) :
    ‖p.normalized N t - p.vi N t / ((tiny p.base N * t : ℝ) : ℂ)‖ ≤
      p.vu 1 * Real.exp (-t) + (10^10*C^5/(2*p.base.w 1)) / t := by
  have hw := p.base.pos 1 p.pos
  rw [normalized, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (p.xd N) ht).le,
    div_le_iff₀ (mul_pos (p.xd N) ht), h.split, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (p.vbw N ht)
    (h.zez ht)).trans_eq ?_)
  rw [tiny]
  field_simp
theorem wbx (p : Pattern k d) {h : ℝ} (hh : 0 < h)
    (hu : 0 < u) (hne : u ≠ 2*h) :
    Tendsto (fun N : ℝ => p.normalized (h*N) (N*u)) atTop (𝓝 (gate h u)) := by
  obtain ⟨C, _, hr⟩ := p.xt
  have ht : Tendsto (fun N : ℝ => N*u) atTop atTop := tendsto_id.atTop_mul_const hu
  have he : Tendsto (fun N : ℝ => p.vu 1 * Real.exp (-(N*u)) +
      (10^10*C^5/(2*p.base.w 1)) / (N*u)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
      (p.vu 1)).add ((tendsto_const_nhds (x := 10^10*C^5/(2*p.base.w 1))).div_atTop ht)
  apply (p.zdl hu hne).congr_dist
  simp only [dist_eq_norm_sub, ← tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ he
  filter_upwards [(tendsto_id.const_mul_atTop hh).eventually hr,
    ht.eventually (eventually_gt_atTop 0)] with N hN hn
  rw [norm_sub_rev]
  exact vfv hN hn
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
variable (p : Pattern k d)
def increment (u : ℝ) := (if u = 0 then 1 else 0 : ℝ) - p.v u
def xan := ∑ u ∈ insert 0 p.base.S, |p.increment u|
def zo (d C : ℝ) := (2*d)^2*(1 + C*Real.exp C)
def xae (N t y : ℝ) :=
  ((p.left N).R t y - (p.right N).R t y) / (tiny p.base N : ℂ)
private def vcf (t y : ℝ) :=
  ∑ u ∈ insert 0 p.base.S, (p.increment u : ℂ) *
    (ek t y u * ((u : ℂ)-p.base.m t y) * ((u : ℂ)-p.base.m t y))
private def xj (t y : ℝ) :=
  ∑ u ∈ insert 0 p.base.S, |p.increment u| * gk t y u
lemma xaz (d : ℝ) (hC : 0 < C) : 0 ≤ zo d C := by
  unfold zo
  positivity
lemma wbf : 0 ≤ p.xan :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
private lemma vee (t y : ℝ) : 0 ≤ p.xj t y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (xf _ _ _).le
private lemma xbe (ht : 0 < t) : Integrable (p.xj t) :=
  integrable_finset_sum _ fun u _ => (zj ht u).const_mul _
private lemma wdo (ht : 0 < t) :
    (∫ y : ℝ, p.xj t y) = p.xan * (√(2*π)/√t) := by
  unfold xj
  rw [integral_finset_sum _ (fun u _ => (zj ht u).const_mul _)]
  simp_rw [integral_const_mul, vaa ht, xan, Finset.sum_mul]
lemma xdu (P : za) (t y : ℝ) : ‖P.D t y‖ = P.Dpos t y := by
  rw [za.xdc, Complex.norm_real, Real.norm_of_nonneg (P.xcn _ _).le]
lemma xbb (N : ℝ) (ht : 0 < t) : Integrable (p.xae N t) :=
  ((((p.left N).zf t).ze ht).sub
    (((p.right N).zf t).ze ht)).div_const _
lemma vbf (N : ℝ) (ht : 0 < t) :
    p.normalized N t = ((√t / √(2*π) : ℝ) : ℂ) * ∫ y : ℝ, p.xae N t y := by
  rw [normalized, vb, za.B, za.B, ← mul_sub,
    ← integral_sub (((p.left N).zf t).ze ht)
      (((p.right N).zf t).ze ht), vck ht]
  unfold xae
  erw [integral_div]
  push_cast
  have hq := Complex.ofReal_ne_zero.mpr (p.xd N).ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
private lemma xcp (t y : ℝ) : ‖p.base.m t y‖ ≤ d := by
  simpa using (p.base.zf t).vae (show 0 ≤ d by linarith [p.radius]) p.bound y
variable {p}
namespace va
private lemma wfu (h : p.va C N) (ht : 0 < t)
    (hTN : t ≤ N) (y : ℝ) :
    ‖(p.left N).m t y - p.base.m t y‖ ≤ 2*d * Real.exp (-N/2) := by
  have hd : 0 < d := by linarith [p.radius]
  have hl := ((p.left N).zf t).D_ne y
  have hb := (p.base.zf t).D_ne y
  have he : ((p.left N).m t y - p.base.m t y) * (p.left N).D t y =
      -(p.base.m t y * (tiny p.base N * ek t y 0)) := by
    rw [sub_mul, za.m, div_mul_cancel₀ _ hl, h.zbi, za.wdq p.xak,
      za.xbj p.xak, mul_add, za.m, div_mul_cancel₀ _ hb]
    ring
  have hsub : p.base.Dpos t y ≤ (p.left N).Dpos t y := by
    rw [h.zbi, za.wbi p.xak]
    exact le_add_of_nonneg_left (mul_nonneg (p.xd N).le (xf _ _ _).le)
  have hs : tiny p.base N * gk t y 0 ≤ 2 * Real.exp (-N/2) * (p.left N).Dpos t y :=
    (p.vgk N ht.le y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
      hsub (p.base.xcn _ _).le (by positivity))
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hl), ← norm_mul, he, norm_neg, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.xd _).le, wah,
    Complex.ofReal_re, xdu]
  exact (mul_le_mul (p.xcp t y) hs
    (mul_nonneg (p.xd _).le (xf _ _ _).le) hd.le).trans_eq (by ring)
private lemma xac (h : p.va C N) (hu : u ∈ (p.right N).S) :
    |(p.right N).w u - p.base.w u| ≤ C * Real.exp C * Real.exp (-N/2) * (p.right N).w u := by
  have hc := h.vr
  have hw := h.right.floor u hu
  have hw' : 1 ≤ Real.exp C * (p.right N).w u := by
    have hh := mul_le_mul_of_nonneg_left hw (Real.exp_pos C).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  calc
    _ ≤ (p.right N).variation p.base :=
      Finset.single_le_sum (f := fun x => |(p.right N).w x - p.base.w x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_union_left _ hu)
    _ ≤ C * Real.exp (-N) := h.ord
    _ ≤ C * Real.exp (-N/2) * (Real.exp C * (p.right N).w u) :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h.xl])) hc.le).trans
        (le_mul_of_one_le_right (by positivity) hw')
    _ = _ := by ring
private lemma wfn (h : p.va C N) (t y : ℝ) :
    ‖(p.right N).m t y - p.base.m t y‖ ≤ 2*d * (C*Real.exp C*Real.exp (-N/2)) := by
  let Q := p.right N
  have hQ := (Q.zf t).D_ne y
  have hc := h.vr
  have hd : 0 < d := by linarith [p.radius]
  have he : (Q.m t y - p.base.m t y) * Q.D t y =
      ∑ u ∈ Q.S, ((Q.w u - p.base.w u : ℝ) : ℂ) *
        (ek t y u * ((u : ℂ) - p.base.m t y)) := by
    have ha : Q.S = Q.S ∪ p.base.S := by
      change (p.right N).S = (p.right N).S ∪ _
      rw [h.zd, Finset.union_idempotent]
    rw [ha, za.van]
    simp only [← mul_assoc, (p.base.zf t).web, sub_zero]
    rw [sub_mul, za.m, div_mul_cancel₀ _ hQ, mul_comm (p.base.m _ _)]
    simp only [za.N, za.D, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hQ), ← norm_mul, he, xdu,
    za.Dpos, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun u hu => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, wah, Complex.ofReal_re]
  have hd' : ‖(u : ℂ) - p.base.m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using h.xap u hu)
      (p.xcp t y))
  have hq := Q.pos u hu
  exact (mul_le_mul (h.xac hu) (mul_le_mul_of_nonneg_left hd' (xf _ _ _).le)
    (mul_nonneg (xf _ _ _).le (norm_nonneg _)) (by unfold Q at hq; positivity)).trans_eq
      (by unfold Q; ring)
lemma xfq (h : p.va C N) (t y : ℝ) :
    p.xae N t y = ∑ u ∈ insert 0 p.base.S,
      (p.increment u : ℂ) * (ek t y u *
        ((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y)) := by
  have he : (p.left N).S ∪ (p.right N).S = insert 0 p.base.S := by
    rw [h.xej, h.zd, Finset.union_eq_left.mpr (Finset.subset_insert _ _)]
  have hv (u : ℝ) : (p.left N).w u - (p.right N).w u = tiny p.base N * p.increment u := by
    rw [h.zgi, h.xfv, increment, add_sub_add_left_eq_sub]
    split <;> ring
  rw [xae, div_eq_iff (Complex.ofReal_ne_zero.mpr (p.xd N).ne'),
    ← he, Finset.sum_mul]
  calc
    _ = ∑ u ∈ (p.left N).S ∪ (p.right N).S,
        (((p.left N).w u - (p.right N).w u : ℝ) : ℂ) *
          (ek t y u * ((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y)) := by
      rw [za.van, ((p.left N).zf t).cross y ((p.right N).m t y),
        ((p.right N).zf t).cross y ((p.left N).m t y)]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [hv, Complex.ofReal_mul]; ring
private lemma vfm (h : p.va C N) (ht : 0 < t) (htN : t ≤ N)
    (y : ℝ) (hu : u ∈ insert 0 p.base.S) :
    ‖((u : ℂ) - (p.left N).m t y) * ((u : ℂ) - (p.right N).m t y) -
      ((u : ℂ) - p.base.m t y) * ((u : ℂ) - p.base.m t y)‖ ≤
      zo d C * Real.exp (-N/2) := by
  have hd : 0 ≤ d := by linarith [p.radius]
  have hm := ((p.left N).zf t).vae hd h.vbc y
  rw [one_mul] at hm
  have hu' : ‖(u : ℂ)‖ ≤ d := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← h.xej] at hu
    exact h.vbc u hu
  have hl : ‖(u : ℂ) - (p.left N).m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu' hm)
  have hb : ‖(u : ℂ) - p.base.m t y‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu' (p.xcp t y))
  have he (u a b c : ℂ) :
      (u-a)*(u-b) - (u-c)*(u-c) = (u-a)*(c-b) + (c-a)*(u-c) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_sub_rev (p.base.m t y) ((p.right N).m t y),
    norm_sub_rev (p.base.m t y) ((p.left N).m t y)]
  exact (add_le_add
    (mul_le_mul hl (h.wfn t y) (norm_nonneg _) (by positivity))
    (mul_le_mul (h.wfu ht htN y) hb (norm_nonneg _) (by positivity))).trans_eq
    (by unfold zo; ring)
private lemma linearization (h : p.va C N) (ht : 0 < t) (htN : t ≤ N)
    (y : ℝ) :
    ‖p.xae N t y - p.vcf t y‖ ≤
      zo d C * Real.exp (-N/2) * p.xj t y := by
  rw [h.xfq, vcf, ← Finset.sum_sub_distrib, xj, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun u hu => ?_
  rw [← mul_sub, mul_assoc (ek _ _ _), mul_assoc (ek _ _ _), ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, wah, Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.vfm ht htN y hu) (xf _ _ _).le)
    (abs_nonneg _)).trans_eq (by ring)
theorem zci (h : p.va C N) {M : ℝ} (hM : p.va C M)
    (hNM : N ≤ M) (ht : 0 < t) (htN : t ≤ N) :
    ‖p.normalized N t - p.normalized M t‖ ≤
      2 * zo d C * p.xan * Real.exp (-N/2) := by
  have hc := xaz d h.vr
  have h₀ (y : ℝ) : ‖p.xae N t y - p.xae M t y‖ ≤
      (2 * zo d C * Real.exp (-N/2)) * p.xj t y := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.vcf t y) _).trans ?_
    rw [norm_sub_rev (p.vcf _ _)]
    refine (add_le_add (h.linearization ht htN y)
      (hM.linearization ht (htN.trans hNM) y)).trans ?_
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -M/2 ≤ -N/2 by linarith)) hc)
      (p.vee t y)
    linarith only [he]
  rw [p.vbf N ht, p.vbf M ht, ← mul_sub,
    ← integral_sub (p.xbb N ht) (p.xbb M ht),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hi := norm_integral_le_of_norm_le
    ((p.xbe ht).const_mul (2 * zo d C * Real.exp (-N/2)))
    (ae_of_all _ h₀)
  rw [integral_const_mul, p.wdo ht] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  field_simp
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
variable {p : Pattern k d} {h M : ℝ} {n : ℕ}
def zx (p : Pattern k d) (h N u : ℝ) :=
  p.normalized N (N*u) - p.normalized (h*N) (N*u)
lemma wbu (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, x^n * Real.exp (-x/b) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/b) (by positivity)
  filter_upwards [h.eventually (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
  rwa [Real.rpow_natCast, show -(1/b)*x = -x/b by ring] at hx
private lemma xfg (hM : p.va C M) (hN : 1 ≤ N) (hd : d ≤ N)
    (hh : 1 ≤ h) (hMN : M ≤ h*N) (hk : 2*(n+1)+1 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 1) (hz : N^(k+4) * √u ≤ 1) :
    ‖p.normalized M (N*u)‖ ≤ p.xr C * h^4 * u^n := by
  have hn : 0 < N := by linarith
  have hl := p.zz hM.vr
  have hd' : 0 < d := by linarith [p.radius]
  have hrt : √(N*u) ≤ N*√u := by
    rw [Real.sqrt_mul hn.le]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨hn.le, by nlinarith⟩) (by positivity)
  have hc : √(N*u)*d ≤ 1 := by
    calc
      _ ≤ N*√u*N := mul_le_mul hrt hd hd'.le (by positivity)
      _ = N^2 * √u := by ring
      _ ≤ N^(k+4) * √u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by omega)) (by positivity)
      _ ≤ 1 := hz
  refine (hM.xdi (by omega) (mul_pos hn hu) hc).trans ?_
  have hrt' := pow_le_pow_of_le_one (Real.sqrt_nonneg u) (Real.sqrt_le_one.mpr hu')
    (show 2*n+1 ≤ k-2 by omega)
  have hm := hM.xl
  have hh' : 0 < h := by linarith
  calc
    _ ≤ p.xr C * (h*N)^4 * (N*√u)^(k-2) := by gcongr
    _ = p.xr C * h^4 * (N^(k-2+4) * (√u)^(k-2)) := by
      rw [mul_pow, mul_pow, pow_add]
      ring
    _ ≤ p.xr C * h^4 * (N^(k+4) * (√u)^(2*n+1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_right₀ hN (by omega)) hrt' (by positivity) (by positivity))
        (by positivity)
    _ = p.xr C * h^4 * u^n * (N^(k+4) * √u) := by
      rw [pow_succ (√u), pow_mul, Real.sq_sqrt hu.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz
def vaz (p : Pattern k d) (C h : ℝ) :=
  2 * p.xr C * h^4 + 2 * zo d C * p.xan
lemma wex (p : Pattern k d) (hC : 0 < C) (h : ℝ) : 0 ≤ p.vaz C h := by
  have := p.zz hC
  have := xaz d hC
  have := p.wbf
  unfold vaz
  positivity
private lemma zec (hN : 1 ≤ N) (hu : 0 < u)
    (hz : 1 ≤ N^(k+4) * √u)
    (hp : N^((k+4)*(2*n)) * Real.exp (-N/2) ≤ 1) :
    Real.exp (-N/2) ≤ u^n := by
  have hn : 0 < N := by linarith
  have he : (N^(k+4)*√u)^(2*n) = N^((k+4)*(2*n))*u^n := by
    rw [mul_pow, ← pow_mul, pow_mul (√u), Real.sq_sqrt hu.le]
  rw [← mul_le_mul_iff_right₀ (show 0 < N^((k+4)*(2*n)) by positivity), ← he]
  exact hp.trans (one_le_pow₀ hz)
private lemma xig (h₁ : p.va C N) (h₂ : p.va C (h*N))
    (hd : d ≤ N) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k)
    (hp : N^((k+4)*(2*n)) * Real.exp (-N/2) ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1) :
    ‖p.zx h N u‖ ≤ p.vaz C h * u^n := by
  have hn := h₁.xl
  have hl := p.zz h₁.vr
  have he := xaz d h₁.vr
  have hi := p.wbf
  have hN : N ≤ h*N := le_mul_of_one_le_left hn.le hh
  rw [zx, vaz, add_mul]
  rcases le_total (N^(k+4) * √u) 1 with hz|hz
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (norm_sub_le _ _).trans
      ((add_le_add (xfg h₁ h₁.N_ge hd hh hN hk hu hu' hz)
        (xfg h₂ h₁.N_ge hd hh le_rfl hk hu hu' hz)).trans_eq (by ring))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (h₁.zci h₂ hN (mul_pos hn hu)
      (mul_le_of_le_one_right hn.le hu')).trans
      (mul_le_mul_of_nonneg_left (zec h₁.N_ge hu hz hp) (by positivity))
def vbl (p : Pattern k d) (C h : ℝ) :=
  2 * (p.xu + p.zak C * Real.exp h)
lemma xdv (p : Pattern k d) (hC : 0 < C) (h : ℝ) : 0 ≤ p.vbl C h := by
  have := p.waz
  have := p.xam hC
  unfold vbl
  positivity
private lemma wfd (hM : p.va C M) (hN : 1 ≤ N) (hh : 1 ≤ h)
    (hMN : M ≤ h*N) (hb : M^4*Real.exp (-M/512) ≤ 1) (hu : 1 ≤ u) :
    ‖p.normalized M (N*u)‖ ≤ (p.xu + p.zak C * Real.exp h) * Real.exp (-u/512) := by
  have hn : 0 < N := by linarith
  have hu' : 0 < u := by linarith
  have hs := p.xam hM.vr
  have hc := p.waz
  rw [add_mul]
  rcases le_total u (256*h) with hle|hle
  · refine le_add_of_nonneg_of_le (by positivity) ((hM.size (mul_pos hn hu')).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hs (Real.one_le_exp_iff.mpr (by linarith))
  · have hT : 256*M ≤ N*u := by nlinarith [mul_le_mul_of_nonneg_left hle hn.le]
    have htu : u ≤ N*u := le_mul_of_one_le_left hu'.le hN
    refine le_add_of_le_of_nonneg ((hM.zdq (mul_pos hn hu')).trans ?_) (by positivity)
    calc
      _ ≤ p.xu * M^4 * Real.exp (M-N*u/128) :=
        div_le_self (by positivity) (hu.trans htu)
      _ ≤ p.xu * M^4 * Real.exp (-M/512 + -u/512) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hM.xl])) (by positivity)
      _ = (p.xu * Real.exp (-u/512)) * (M^4 * Real.exp (-M/512)) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hb
lemma vhg (p : Pattern k d) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ u : ℝ, 0 < u →
      (u ≤ 1 → ‖p.zx h N u‖ ≤ p.vaz C h * u^n) ∧
      (1 ≤ u → ‖p.zx h N u‖ ≤ p.vbl C h * Real.exp (-u/512)) := by
  obtain ⟨C, hC, hreg⟩ := p.xt
  refine ⟨C, by linarith, ?_⟩
  have hh' : 0 < h := by linarith
  have htop : Tendsto (fun N : ℝ => h*N) atTop atTop := tendsto_id.const_mul_atTop hh'
  have hb := wbu 4 (by norm_num : (0:ℝ)<512)
  filter_upwards [hreg, htop.eventually hreg, eventually_ge_atTop d, hb, htop.eventually hb,
    wbu ((k+4)*(2*n)) (by norm_num : (0:ℝ)<2)] with N h₁ h₂ hd hb₁ hb₂ h₃
  intro u hu
  refine ⟨xig h₁ h₂ hd hh hk h₃ hu, fun hu' => ?_⟩
  have hNM := le_mul_of_one_le_left h₁.xl.le hh
  unfold zx
  exact (norm_sub_le _ _).trans
    ((add_le_add (wfd h₁ h₁.N_ge hh hNM hb₁ hu')
      (wfd h₂ h₁.N_ge hh le_rfl hb₂ hu')).trans_eq (by unfold vbl; ring))
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
variable {h : ℝ} {n : ℕ}
namespace Mellin
def wave (ζ : ℂ) (u : ℝ) : ℂ := (u : ℂ)^(-Complex.I*ζ)
lemma zcb (ζ : ℂ) : Measurable (wave ζ) := by
  unfold wave
  fun_prop
lemma vce (hu : 0 < u) : Continuous (fun ζ : ℂ => wave ζ u) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
lemma xdm (ζ : ℂ) (hu : 0 < u) : ContinuousAt (wave ζ) u :=
  Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl hu))
lemma wfk (ζ : ℂ) (hu : 0 < u) : ‖wave ζ u‖ = u ^ ζ.im := by
  rw [wave, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp
lemma zei (hz : |ζ.im| ≤ n) (hu : 0 < u) (hu' : u ≤ 1) :
    ‖wave ζ u‖ ≤ (u^n)⁻¹ := by
  rw [wfk ζ hu, ← Real.rpow_natCast, ← Real.rpow_neg hu.le]
  exact Real.rpow_le_rpow_of_exponent_ge hu hu' (abs_le.mp hz).1
lemma xeq (hz : |ζ.im| ≤ n) (hu : 1 ≤ u) :
    ‖wave ζ u‖ ≤ u^n := by
  rw [wfk ζ (zero_lt_one.trans_le hu), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hu (abs_le.mp hz).2
lemma zag (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u^n * Real.exp (-u/b)) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by norm_num : (0:ℝ) < 1) (show 0 < 1/b by positivity)
  simpa only [Real.rpow_one, Real.rpow_natCast, show ∀ u : ℝ, -(1/b)*u = -u/b from
    fun u => by ring] using hi
end Mellin
lemma za.vdc (P : za) : Measurable P.B := by
  have hi : StronglyMeasurable (Function.uncurry P.R) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry za.R za.m za.N za.D ek
    fun_prop
  exact Measurable.mul (by unfold xx; fun_prop)
    (StronglyMeasurable.integral_prod_right hi).measurable
namespace Pattern
open Mellin
variable (p : Pattern k d)
lemma wag (N : ℝ) : Measurable (p.normalized N) := by
  unfold normalized vb
  have h₁ := (p.left N).vdc
  have h₂ := (p.right N).vdc
  fun_prop
lemma xeu (h N : ℝ) : Measurable (p.zx h N) := by
  unfold zx
  have h₁ := p.wag N
  have h₂ := p.wag (h*N)
  fun_prop
lemma xcw (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ n → ∀ u : ℝ, 0 < u →
        ‖Mellin.wave ζ u * p.zx h N u‖ ≤ b u := by
  obtain ⟨C, hc, he⟩ := p.vhg hh hk
  let b₀ := fun u : ℝ => p.vaz C h * Real.exp 1 * (u^0 * Real.exp (-u/512))
  let b₁ := fun u : ℝ => p.vbl C h * (u^n * Real.exp (-u/512))
  have hi₀ : IntegrableOn b₀ (Ioi 0) :=
    (zag 0 (by norm_num : (0:ℝ) < 512)).const_mul _
  have hi₁ : IntegrableOn b₁ (Ioi 0) :=
    (zag n (by norm_num : (0:ℝ) < 512)).const_mul _
  refine ⟨b₀+b₁, hi₀.add hi₁, ?_⟩
  have h₀ := p.wex hc h
  have h₁ := p.xdv hc h
  filter_upwards [he] with N hN
  intro ζ hz u hu
  rw [norm_mul, Pi.add_apply]
  unfold b₀ b₁
  rcases le_total u 1 with hu'|hu'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ (u^n)⁻¹ * (p.vaz C h * u^n) :=
        mul_le_mul (zei hz hu hu') ((hN u hu).1 hu') (norm_nonneg _) (by positivity)
      _ = p.vaz C h := by field_simp
      _ ≤ _ := by
        rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right h₀ (Real.one_le_exp_iff.mpr (by linarith))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul (xeq hz hu') ((hN u hu).2 hu')
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
variable {h : ℝ} {n : ℕ}
namespace Pattern
def wau (p : Pattern k d) (h N : ℝ) (ζ : ℂ) :=
  ∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.zx h N u
def xai (h : ℝ) (ζ : ℂ) :=
  -(∫ u in (2:ℝ)..2*h, Mellin.wave ζ u)
lemma zeo (hh : 1 ≤ h) (ζ : ℂ) :
    xai h ζ =
      ∫ u : ℝ in Ioi 0, Mellin.wave ζ u * (gate 1 u - gate h u) := by
  let E := Ico (2 : ℝ) (2*h)
  have hsub : E ⊆ Ioi 0 := fun u hu => lt_of_lt_of_le (by norm_num) hu.1
  have he : (fun u => Mellin.wave ζ u * (gate 1 u - gate h u)) =
      fun u => -(E.indicator (Mellin.wave ζ) u) := by
    funext u
    unfold E gate
    rcases lt_or_ge u 2 with hu|hu
    · rw [if_pos (by linarith), if_pos (by linarith), sub_self, mul_zero,
        Set.indicator_of_notMem (fun e => hu.not_ge e.1), neg_zero]
    by_cases e : u < 2*h
    · rw [if_neg (by linarith), if_pos e, zero_sub, mul_neg_one,
        Set.indicator_of_mem (mem_Ico.mpr ⟨hu, e⟩)]
    · rw [if_neg (by linarith), if_neg e, sub_zero, mul_zero,
        Set.indicator_of_notMem (fun a => e a.2), neg_zero]
  rw [he, integral_neg, setIntegral_indicator measurableSet_Ico,
    inter_eq_self_of_subset_right hsub, xai, intervalIntegral.integral_of_le
      (by linarith : (2:ℝ) ≤ 2*h), ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ico]
lemma weo (p : Pattern k d) (hh : 1 ≤ h) (hu : 0 < u)
    (h₁ : u ≠ 2) (h₂ : u ≠ 2*h) :
    Tendsto (fun N : ℝ => p.zx h N u) atTop (𝓝 (gate 1 u - gate h u)) := by
  have h₀ := p.wbx zero_lt_one hu (by simpa using h₁)
  simp only [one_mul] at h₀
  exact h₀.sub (p.wbx (by linarith : 0 < h) hu h₂)
theorem vcn (p : Pattern k d) (hh : 1 ≤ h)
    (hk : 2*(n+1)+1 ≤ k) (hz : |ζ.im| < n) :
    Tendsto (fun z : ℝ × ℂ => p.wau h z.1 z.2)
      (atTop ×ˢ 𝓝 ζ) (𝓝 (xai h ζ)) := by
  obtain ⟨b, hb, hbound⟩ := p.xcw hh hk
  have hζ : ∀ᶠ w : ℂ in 𝓝 ζ, |w.im| ≤ n :=
    Complex.continuous_im.abs.continuousAt.eventually (ge_mem_nhds hz)
  rw [zeo hh]
  unfold wau
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
  · exact Eventually.of_forall fun z =>
      ((Mellin.zcb z.2).mul (p.xeu h z.1)).aestronglyMeasurable
  · filter_upwards [tendsto_fst.eventually hbound, tendsto_snd.eventually hζ]
      with z hN hw
    exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => hN z.2 hw u hu
  · have h₁ : ∀ᵐ u : ℝ, u ≠ 2 := by simp [ae_iff]
    have h₂ : ∀ᵐ u : ℝ, u ≠ 2*h := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae h₁,
      ae_restrict_of_ae h₂] with u hu hu₁ hu₂
    exact (((Mellin.vce hu).tendsto ζ).comp tendsto_snd).mul
      ((p.weo hh hu hu₁ hu₂).comp tendsto_fst)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
variable {h M : ℝ} {n : ℕ}
namespace Mellin
open Complex (I)
def wb (ζ : ℂ) (F : ℂ → ℂ) (s : ℂ) := s^(-1 - I*ζ) * F s
lemma wep (ζ : ℂ) (hu : 0 < u) :
    (u : ℂ)^(-1 - I*ζ) = wave ζ u / (u : ℂ) := by
  rw [wave, show -1 - I*ζ = -I*ζ-1 by ring,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.cpow_one]
lemma wgl (ζ : ℂ) (hN : 0 < N) (hu : 0 < u) :
    (N : ℂ)^(I*ζ) * wave ζ (N*u) = wave ζ u := by
  rw [wave, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hN.le hu.le,
    ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne'),
    show I*ζ + -I*ζ = 0 by ring, Complex.cpow_zero, one_mul]
  rfl
lemma xim (ζ : ℂ) (x : ℝ) :
    wave ζ (Real.exp x) = Complex.exp (-I * ζ * x) := by
  rw [wave, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]
end Mellin
namespace Pattern
open Complex (I)
variable (p : Pattern k d)
lemma wgh (N x : ℝ) : p.vb N (Real.exp x) = (p.diff N x : ℂ) := by
  rw [vb, za.wgd _ (Real.exp_pos x), za.wgd _ (Real.exp_pos x)]
  simp only [diff, za.xb, Complex.ofReal_sub]
theorem wdg (N : ℝ) (ζ : ℂ) :
    p.score N ζ = ∫ t : ℝ in Ioi 0, Mellin.wb ζ (p.vb N) t := by
  rw [← Real.range_exp, ← image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  unfold score
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Mellin.wb, p.wgh, Mellin.wep ζ (Real.exp_pos x),
    Mellin.xim, abs_of_pos (Real.exp_pos x)]
  erw [Complex.real_smul]
  have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  field_simp
private lemma zgv (M : ℝ) (ζ : ℂ) (hN : 0 < N) (hu : 0 < u) :
    Mellin.wave ζ u * p.normalized M (N*u) =
      ((N : ℂ)^(I*ζ) / (tiny p.base M : ℂ)) *
        Mellin.wb ζ (p.vb M) ((N*u : ℝ) : ℂ) := by
  rw [normalized, Mellin.wb, Mellin.wep ζ (mul_pos hN hu),
    ← Mellin.wgl ζ hN hu, Complex.ofReal_mul (tiny p.base M)]
  ring
lemma waw (M : ℝ) (ζ : ℂ) (hN : 0 < N) :
    (∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.normalized M (N*u)) =
      (N : ℂ)^(-1+I*ζ) * (p.score M ζ / (tiny p.base M : ℂ)) := by
  have he : (∫ u : ℝ in Ioi 0, Mellin.wave ζ u * p.normalized M (N*u)) =
      (∫ u : ℝ in Ioi 0, ((N : ℂ)^(I*ζ) / (tiny p.base M : ℂ)) *
        Mellin.wb ζ (p.vb M) ((N*u : ℝ) : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => p.zgv M ζ hN hu)
  rw [he, p.wdg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN.ne'),
    Complex.cpow_neg_one]
  erw [integral_const_mul, integral_comp_mul_left_Ioi
    (fun t : ℝ => Mellin.wb ζ (p.vb M) t) 0 hN,
    mul_zero, Complex.real_smul, Complex.ofReal_inv]
  ring
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
variable {h M : ℝ} {n : ℕ}
namespace Mellin
lemma vdo {f : ℝ → ℂ} {B b : ℝ} (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : Measurable f)
    (h₀ : ∀ u : ℝ, 0 < u → u ≤ 1 → ‖f u‖ ≤ A)
    (h₁ : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ B * (u^n * Real.exp (-u/b))) :
    IntegrableOn f (Ioi 0) := by
  have hi := ((zag 0 hb).const_mul (A*Real.exp (1/b))).add
    ((zag n hb).const_mul B)
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 0 < u at hu
  rw [Pi.add_apply]
  rcases le_total u 1 with h|h
  · refine le_add_of_le_of_nonneg ((h₀ u hu h).trans ?_) (by positivity)
    rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hA (Real.one_le_exp_iff.mpr ?_)
    rw [← add_div]
    exact div_nonneg (by linarith) hb.le
  · exact le_add_of_nonneg_of_le (by positivity) (h₁ u h)
end Mellin
namespace Pattern
variable {p : Pattern k d}
private lemma zhk (h : p.va C M) (hk : 2 ≤ k) (ht : 0 < t) :
    ‖p.normalized M t‖ ≤
      (p.xr C*M^4 + p.zak C*d^(k-2)) * (√t)^(k-2) := by
  have hd : 0 < d := by linarith [p.radius]
  have hc := p.zz h.vr
  have hb := p.xam h.vr
  rw [add_mul]
  rcases le_total (√t*d) 1 with hs|hs
  · exact le_add_of_le_of_nonneg (h.xdi hk ht hs) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((h.size ht).trans ?_)
  rw [mul_assoc, ← mul_pow, mul_comm d]
  exact le_mul_of_one_le_right hb (one_le_pow₀ hs)
lemma va.xeg (h : p.va C M) (hk : 2*(n+1) ≤ k) (hz : |ζ.im| ≤ n)
    (hN : 1 ≤ N) :
    IntegrableOn (fun u => Mellin.wave ζ u * p.normalized M (N*u)) (Ioi 0) := by
  have hn : 0 < N := by linarith
  have hd : 0 < d := by linarith [p.radius]
  have hc := p.zz h.vr
  have hb := p.xam h.vr
  have ha := p.waz
  let A := p.xr C*M^4 + p.zak C*d^(k-2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine Mellin.vdo (n := n) (A := A * (√N)^(k-2))
    (B := p.xu * M^4 * Real.exp M) (by norm_num : (0:ℝ)<512)
    (by positivity) (by positivity)
    ((Mellin.zcb ζ).mul ((p.wag M).comp (by fun_prop))) ?_ ?_
  · intro u hu hu'
    rw [norm_mul]
    have hrt : (√u)^(k-2) ≤ u^n := by
      convert pow_le_pow_of_le_one (Real.sqrt_nonneg u) (Real.sqrt_le_one.mpr hu')
        (show 2*n ≤ k-2 by omega) using 1
      all_goals first | rfl | rw [pow_mul, Real.sq_sqrt hu.le]
    refine (mul_le_mul (Mellin.zei hz hu hu')
      (zhk h (by omega) (mul_pos hn hu)) (norm_nonneg _) (by positivity)).trans ?_
    rw [Real.sqrt_mul hn.le, mul_pow]
    calc
      _ ≤ (u^n)⁻¹ * (A * ((√N)^(k-2) * u^n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrt (by positivity)) hA) (by positivity)
      _ = _ := by field_simp
  · intro u hu
    have hu' : 0 < u := by linarith
    have h₁ : u ≤ N*u := le_mul_of_one_le_left hu'.le hN
    rw [norm_mul]
    refine (mul_le_mul (Mellin.xeq hz hu) (h.zdq (mul_pos hn hu'))
      (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ u^n * (p.xu * M^4 * Real.exp (M-N*u/128)) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) (hu.trans h₁)) (by positivity)
      _ ≤ u^n * (p.xu * M^4 * Real.exp (M + -u/512)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
open Complex (I)
lemma xcq (hN : p.va C N) (hM : p.va C (h*N))
    (hk : 2*(n+1) ≤ k) (hz : |ζ.im| ≤ n) :
    p.wau h N ζ = (N : ℂ)^(-1+I*ζ) *
      (p.score N ζ / (tiny p.base N : ℂ) - p.score (h*N) ζ / (tiny p.base (h*N) : ℂ)) := by
  unfold wau zx
  simp_rw [mul_sub]
  rw [integral_sub (hN.xeg hk hz hN.N_ge) (hM.xeg hk hz hN.N_ge),
    p.waw N ζ hN.xl, p.waw (h*N) ζ hN.xl]
theorem zee (p : Pattern k d) (hh : 1 ≤ h) (hk : 2*(n+1)+1 ≤ k)
    (hz : |ζ.im| < n) :
    Tendsto (fun z : ℝ × ℂ => (z.1 : ℂ)^(-1+I*z.2) *
      (p.score z.1 z.2 / (tiny p.base z.1 : ℂ) -
        p.score (h*z.1) z.2 / (tiny p.base (h*z.1) : ℂ)))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (-(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)))) := by
  obtain ⟨C, _, hr⟩ := p.xt
  have htop : Tendsto (fun N : ℝ => h*N) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have hζ : ∀ᶠ w : ℂ in 𝓝 ζ, |w.im| ≤ n :=
    Complex.continuous_im.abs.continuousAt.eventually (ge_mem_nhds hz)
  refine (p.vcn hh hk hz).congr' ?_
  filter_upwards [tendsto_fst.eventually hr, tendsto_fst.eventually (htop.eventually hr),
    tendsto_snd.eventually hζ] with z hN hM hw
  exact xcq hN hM (by omega) hw
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {k : ℕ} {P Q : za} {q r d C L A K N T S x y u t : ℝ} {s ζ : ℂ}
namespace Pattern
open Complex (I)
variable {n : ℕ} {h : ℝ} {S : Set ℂ}
private lemma wgo (hc : IsCompact S) :
    ∀ᶠ u : ℝ in 𝓝 2, ∀ ζ ∈ S, 0 < (Mellin.wave ζ u / Mellin.wave ζ 2).re := by
  apply hc.eventually_forall_of_forall_eventually
  intro ζ _
  have hw : Mellin.wave ζ 2 ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have ha : ContinuousAt (fun z : ℝ × ℂ => Mellin.wave z.2 z.1) (2, ζ) :=
    ContinuousAt.cpow (f := fun z : ℝ × ℂ => (z.1 : ℂ))
      (g := fun z => -I*z.2) (by fun_prop) (by fun_prop)
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))
  have hb : ContinuousAt (fun z : ℝ × ℂ => Mellin.wave z.2 2) (2, ζ) :=
    (Mellin.vce (by norm_num : (0:ℝ)<2)).continuousAt.comp continuousAt_snd
  have hd : ContinuousAt (fun z : ℝ × ℂ =>
      (Mellin.wave z.2 z.1 / Mellin.wave z.2 2).re) (2, ζ) :=
    Complex.continuous_re.continuousAt.comp (ha.div hb hw)
  exact hd.tendsto.eventually_const_lt (by simp [div_self hw])
private lemma zit (hh : 1 < h)
    (hw : ∀ u ∈ Icc 2 (2*h), 0 < (Mellin.wave ζ u / Mellin.wave ζ 2).re) :
    xai h ζ ≠ 0 := by
  have hh' : 2 < 2*h := by linarith
  let g (u : ℝ) := Mellin.wave ζ u / Mellin.wave ζ 2
  have hg : ContinuousOn g (Icc 2 (2*h)) :=
    fun u hu => ((Mellin.xdm ζ
      (lt_of_lt_of_le (by norm_num) hu.1)).div_const _).continuousWithinAt
  have hi : IntegrableOn g (Ioc 2 (2*h)) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos := intervalIntegral.integral_pos hh'
    (f := fun u => (g u).re) (Complex.continuous_re.comp_continuousOn hg)
    (fun u hu => (hw u (Ioc_subset_Icc_self hu)).le)
    ⟨2, left_mem_Icc.mpr hh'.le, hw _ (left_mem_Icc.mpr hh'.le)⟩
  rw [intervalIntegral.integral_of_le hh'.le] at hpos
  erw [integral_re hi] at hpos
  intro he
  rw [xai, neg_eq_zero, intervalIntegral.integral_of_le hh'.le] at he
  unfold g at hpos
  erw [integral_div, he, zero_div, map_zero] at hpos
  exact lt_irrefl _ hpos
theorem zbz (hc : IsCompact S) :
    ∃ h : ℝ, 1 < h ∧ ∀ ζ ∈ S, xai h ζ ≠ 0 := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (wgo hc)
  obtain ⟨h, hh, hh'⟩ := exists_between (show 1 < b/2 by linarith [hab.2])
  refine ⟨h, hh, fun ζ hz => zit hh fun u hu => ?_⟩
  exact hsub (show u ∈ Ioo a b from
    ⟨hab.1.trans_le hu.1, hu.2.trans_lt (by linarith)⟩) ζ hz
private lemma zgq (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ)) :
    ∃ n : ℕ, K < n ∧ 2*(n+1)+1 ≤ k := by
  let n := ⌊K⌋₊ + 1
  have h₁ : K < (n : ℝ) := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h₂ : (n : ℝ) ≤ K+1 := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  have h₃ : 2*(n+1) < k := by
    have hx : (2:ℝ)*((n:ℝ)+1) < k := by linarith
    exact_mod_cast hx
  exact ⟨n, h₁, h₃⟩
theorem zib (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (hh : 1 ≤ h) (hz : |ζ.im| ≤ K) :
    Tendsto (fun z : ℝ × ℂ => (z.1 : ℂ)^(-1+I*z.2) *
      (p.score z.1 z.2 / (tiny p.base z.1 : ℂ) -
        p.score (h*z.1) z.2 / (tiny p.base (h*z.1) : ℂ)))
      (atTop ×ˢ 𝓝 ζ) (𝓝 (-(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)))) := by
  obtain ⟨_, hn, hkn⟩ := zgq hK hk
  exact p.zee hh hkn (hz.trans_lt hn)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}
variable {S : Set ℂ}
def vx (p : Pattern k d) (N M : ℝ) (ζ : ℂ) :=
  p.score N ζ / (tiny p.base N : ℂ) - p.score M ζ / (tiny p.base M : ℂ)
theorem wde (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ K) :
    ∃ h : ℝ, 1 < h ∧ ∀ᶠ N : ℝ in atTop, ∀ ζ ∈ S, p.vx N (h*N) ζ ≠ 0 := by
  obtain ⟨h, hh, he⟩ := zbz hc
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ z : ℝ × ℂ in atTop ×ˢ 𝓝ˢ S,
      p.vx z.1 (h*z.1) z.2 ≠ 0 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.mpr fun ζ => eventually_iSup.mpr fun hz => ?_
    filter_upwards [(p.zib hK hk hh.le (hs ζ hz)).eventually (eventually_ne_nhds
      (show -(∫ u in (2:ℝ)..2*h, (u : ℂ)^(-I*ζ)) ≠ 0 from he ζ hz))] with z hn
    intro he'
    exact hn (mul_eq_zero_of_right _ he')
  exact hev.curry.mono fun _ hw => hw.self_of_nhdsSet
theorem ves (p : Pattern k d) (hK : 1 ≤ K) (hk : 2*(K+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ K → AnalyticAt ℂ (p.score N) ζ)
    (H : ℝ) (hc : IsCompact S) (hs : ∀ ζ ∈ S, |ζ.im| ≤ K) :
    ∃ N M : ℝ, ∃ a b : ℂ → ℂ, H ≤ N ∧ H ≤ M ∧ AnalyticOnNhd ℂ a S ∧
      AnalyticOnNhd ℂ b S ∧ ∀ ζ ∈ S, a ζ * p.score N ζ + b ζ * p.score M ζ = 1 := by
  obtain ⟨h,hh,he⟩ := p.wde hK hk hc hs
  have ht : Tendsto (fun N : ℝ => h*N) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  obtain ⟨N,hn,hN,hM,hl,hr⟩ := (he.and (ha.and ((ht.eventually ha).and
    ((eventually_ge_atTop H).and (ht.eventually (eventually_ge_atTop H)))))).exists
  let M := h*N
  have hd : AnalyticOnNhd ℂ (p.vx N M)⁻¹ S := by
    intro ζ hz
    exact ((hN ζ (hs ζ hz)).div_const.sub
      (hM ζ (hs ζ hz)).div_const).inv (hn ζ hz)
  refine ⟨N, M, fun z => (p.vx N M z)⁻¹ / (tiny p.base N : ℂ),
    fun z => -(p.vx N M z)⁻¹ / (tiny p.base M : ℂ),
    hl, hr, fun z hz => (hd z hz).div_const, fun z hz => (hd z hz).neg.div_const, ?_⟩
  intro ζ hz
  refine Eq.trans ?_ (inv_mul_cancel₀ (hn ζ hz))
  unfold M vx
  ring
theorem zet (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (H R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, |j| ≤ R →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.vj H L j N₁ a₁ ∧ p.vj H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1 := by
  let S := {z : ℂ | |z.re| ≤ R+200000 ∧ |z.im| ≤ 100000}
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0:ℂ) (R+200000+100000)).of_isClosed_subset
      ((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2)
  obtain ⟨N,M,a,b,hN,hM,ha',hb,he⟩ := p.ves (by norm_num) hk ha H hc
    (fun z hz => by linarith [hz.2])
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha'.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
  have h₁ : Tendsto (fun L : ℝ => Real.exp (L/100)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 100))
  have h₂ : Tendsto (fun L : ℝ => 500*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 500)
  filter_upwards [h₁.eventually (eventually_ge_atTop A),h₁.eventually (eventually_ge_atTop B),
    h₂.eventually (eventually_ge_atTop N),h₂.eventually (eventually_ge_atTop M)]
      with L hLA hLB hLN hLM
  intro j hj
  have hin (z : ℂ) (hz : |z.re-j| ≤ 200000) (hi : |z.im| ≤ 100000) : z ∈ S := by
    refine ⟨?_,hi⟩
    have htri := abs_add_le j (z.re-j)
    rw [add_sub_cancel] at htri
    linarith
  have hC : Real.exp (L/100) ≤ cost j * Real.exp (L/100) :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  exact ⟨N,M,a,b,⟨hN,hLN,fun z hr hi => ha' z (hin z hr hi),
    fun z hr hi => (hA z (hin z hr hi)).trans (hLA.trans hC)⟩,
    ⟨hM,hLM,fun z hr hi => hb z (hin z hr hi),
    fun z hr hi => (hB z (hin z hr hi)).trans (hLB.trans hC)⟩,
    fun z hr hi => he z (hin z hr hi)⟩
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N x t z A : ℝ} {s ζ : ℂ}
lemma xq (hN : 10000 ≤ N) : 10000 ≤ start N := by unfold start; linarith
lemma whd {x : ℝ} (hx : 0 < x) (t : ℝ) : line x t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  exact hx.ne' h'
lemma vaq (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) :
    1 ≤ ‖line x t‖ ∧ ‖line x t‖ ≤ (1001/1000) * x := by
  constructor
  · exact le_trans (by rw [wd]; linarith : 1 ≤ (line x t).re) (Complex.re_le_norm _)
  · rw [line,Complex.norm_add_mul_I,Real.sqrt_le_iff]
    have h : |t| ≤ 20 := abs_le.mpr ⟨by linarith [ht.1,height_le],by linarith [ht.2]⟩
    exact ⟨by linarith,by nlinarith [sq_abs t,abs_nonneg t]⟩
lemma wfa (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) (z : ℝ) :
    ‖Complex.exp (-(z:ℂ)^2 / (2*line x t))‖ ≤ Real.exp (-(49/100)*z^2/x) := by
  have hxp : 0 < x := by linarith
  have hsp : 0 < ‖line x t‖ := lt_of_lt_of_le one_pos (vaq hx ht).1
  have h : ‖line x t‖^2 ≤ 100/98 * x^2 := by
    nlinarith [pow_le_pow_left₀ hsp.le (vaq hx ht).2 2,sq_nonneg x]
  rw [Complex.norm_exp,Real.exp_le_exp,← Complex.ofReal_pow]
  simp only [Complex.div_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,zero_div,add_zero,Complex.mul_re,wd,Complex.normSq_eq_norm_sq,norm_mul]
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg z)]
lemma zdj (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    {b : ℝ} (hb : ‖(line x t)^expo ζ‖ ≤ Real.exp b) (z : ℝ) :
    ‖num ζ z (line x t)‖ ≤ Real.exp (b - 49/100*z^2/x) := by
  have h₁ : ‖(Real.tanh z : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (Real.abs_tanh_lt_one z).le
  rw [num,norm_mul,norm_pow,norm_mul,sub_eq_add_neg,Real.exp_add,← neg_div,← neg_mul]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) h₁)).trans
      (mul_le_mul hb (wfa hx ht z) (norm_nonneg _) (Real.exp_nonneg _))
lemma vde (h : 0 ≤ Real.cos (s.im/2)) (a : ℝ) :
    Real.exp (max 0 (s.re/2 - a)) ≤ ‖den a s‖ := by
  let w := Complex.exp (s/2-a)
  have hr : 0 ≤ w.re := by
    unfold w
    rw [Complex.exp_re]
    simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.ofReal_im,sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) h
  have h₁ : 1 ≤ ‖1+w‖ :=
    le_trans (by simp [hr] : 1 ≤ (1+w).re) (Complex.re_le_norm _)
  have h₂ : ‖w‖ ≤ ‖1+w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,zero_add]
    nlinarith
  have he : Real.exp (s.re/2 - a) = ‖w‖ := by
    simp [w,Complex.norm_exp]
  change _ ≤ ‖1+w‖
  rcases le_total 0 (s.re/2-a) with hv|hv
  · rwa [max_eq_right hv,he]
  · rwa [max_eq_left hv,Real.exp_zero]
lemma wee : 0 ≤ Real.cos (-height/2) := by
  rw [height,neg_div,Real.cos_neg,show 5*π/2 = π/2 + 2*π by ring,
    Real.cos_add_two_pi,Real.cos_pi_div_two]
lemma zdi (hN : 10000 ≤ N) (t z : ℝ) :
    1/2 ≤ ‖den (level N z) (line (start N) t)‖ := by
  let w := Complex.exp (line (start N) t/2 - level N z)
  have h : ‖w‖ ≤ 1/2 := by
    simp only [w,Complex.norm_exp,Complex.sub_re,Complex.div_ofNat_re,wd,Complex.ofReal_re]
    rw [show start N/2 - level N z = -(level N z - start N/2) by ring,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have ht := wbs N z
    unfold start
    linarith [Real.add_one_le_exp (level N z - 3*N/2/2)]
  have ht := norm_sub_norm_le (1:ℂ) (-w)
  rw [norm_one,norm_neg,sub_neg_eq_add] at ht
  exact le_trans (by linarith : 1/2 ≤ 1-‖w‖) ht
lemma zia (hx : 2*(A+1) ≤ x) (t : ℝ) :
    Real.exp (x/2-A)/2 ≤ ‖den A (line x t)‖ := by
  let w := Complex.exp (line x t/2-A)
  have h : ‖w‖ = Real.exp (x/2-A) := by simp [w,Complex.norm_exp]
  have h₁ : 2 ≤ ‖w‖ := by rw [h]; linarith [Real.add_one_le_exp (x/2-A)]
  have h₂ := norm_sub_norm_le w (-(1:ℂ))
  rw [norm_neg,norm_one,sub_neg_eq_add,add_comm w] at h₂
  change _ ≤ ‖1+w‖
  linarith
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N x t B A : ℝ} {ζ : ℂ}
lemma vay (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0) (ζ : ℂ) :
    ‖(line x t)^expo ζ‖ ≤ Real.exp (zw |ζ.im| + x/1000 + |ζ.re| * π) :=
  xec ζ (vaq hx ht).1 ((vaq hx ht).2.trans (by linarith))
lemma vej (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    (hc : 0 ≤ Real.cos (t/2)) (N z b : ℝ) (hb : ‖(line x t)^expo ζ‖ ≤ Real.exp b) :
    ‖kernel N ζ z (line x t)‖ ≤
      Real.exp (b - 49/100*z^2/x - max 0 (x/2-level N z)) := by
  have hd := vde (s:=line x t) (by simpa using hc) (level N z)
  rw [wd] at hd
  rw [kernel,norm_div,Real.exp_sub]
  exact div_le_div₀ (Real.exp_nonneg _) (zdj hx ht hb z) (Real.exp_pos _) hd
lemma wdu (A x : ℝ) : den A x ≠ 0 := by
  have h := vde (s:=(x:ℂ)) (by simp) A
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le h)
lemma zft (A x : ℝ) : den A (line x (-height)) ≠ 0 := by
  have h := vde (s:=line x (-height)) (by rw [vd]; exact wee) A
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le h)
lemma weq (hN : 10000 ≤ N) (t z : ℝ) :
    den (level N z) (line (start N) t) ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (zdi hN t z))
private lemma wfc (x N z : ℝ) :
    3/10 * (x/2 - N - |z|) ≤ max 0 (x/2-level N z) := by
  linarith [le_max_left (0:ℝ) (x/2-level N z),le_max_right (0:ℝ) (x/2-level N z),wgp N z]
def zad (N : ℝ) (ζ : ℂ) := zw |ζ.im| + |ζ.re| * π + N
lemma ven (hN : 10000 ≤ N) (hx : start N ≤ x) (ζ : ℂ) (z : ℝ) :
    ‖kernel N ζ z x‖ ≤
      Real.exp (zad N ζ) * Real.exp (-(1/100)*x) * Real.exp (-(1/100)*|z|) := by
  have hx' := (xq hN).trans hx
  have hp : 0 < x := by linarith
  have ht : (0:ℝ) ∈ Icc (-height) 0 := ⟨by linarith [height_pos],le_rfl⟩
  have h := vej hx' ht (by simp) N z _ (vay hx' ht ζ)
  rw [zk] at h
  refine h.trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₁ : 31/100*|z| ≤ 13/100*x + 49/100*z^2/x := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith [sq_nonneg (x-2*|z|),sq_abs z,mul_nonneg hp.le (abs_nonneg z)]
  unfold zad
  linarith [wfc x N z]
lemma vat (hN : 10000 ≤ N) (ht : t ∈ Icc (-height) 0) (ζ : ℂ) (z : ℝ) :
    ‖kernel N ζ z (line (start N) t)‖ ≤
      (2 * Real.exp (zad N ζ)) * Real.exp (-(49/100/start N)*z^2) := by
  have hx := xq hN
  have hb : ‖(line (start N) t)^expo ζ‖ ≤ Real.exp (zad N ζ) :=
    (vay hx ht ζ).trans (Real.exp_le_exp.mpr (by unfold start zad; linarith))
  rw [kernel,norm_div]
  refine (div_le_div₀ (Real.exp_nonneg _) (zdj hx ht hb z)
    (by norm_num : (0:ℝ) < 1/2) (zdi hN t z)).trans_eq ?_
  rw [Real.exp_sub,div_eq_mul_inv _ (Real.exp _),← Real.exp_neg,
    show -(49/100*z^2/start N) = -(49/100/start N)*z^2 by ring]
  ring
lemma xap (hx : 10000 ≤ x) (ht : t ∈ Icc (-height) 0)
    (ζ : ℂ) (N z : ℝ) (hx' : 2*(level N z+1) ≤ x) :
    ‖kernel N ζ z (line x t)‖ ≤
      2 * Real.exp (zad (level N z) ζ) * Real.exp (-(1/4)*x) := by
  rw [kernel,norm_div]
  have h := zdj hx ht (vay hx ht ζ) z
  refine (div_le_div₀ (Real.exp_nonneg _) h (by positivity) (zia hx' t)).trans ?_
  rw [div_div_eq_mul_div,mul_comm _ 2,mul_div_assoc,← Real.exp_sub,mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hp : 0 < x := by linarith
  unfold zad
  linarith [show 0 ≤ 49/100*z^2/x from by positivity]
structure wc (B N : ℝ) (ζ : ℂ) : Prop where
  xc : 10000 ≤ N
  freq : 99/100 * N^2 ≤ π * ζ.re
  band : |ζ.im| ≤ B
lemma wc.pos (h : wc B N ζ) : 0 < N := by linarith [h.xc]
lemma wc.omega (h : wc B N ζ) : 0 < ζ.re := by
  have hn := h.pos
  have hp : 0 < π * ζ.re := lt_of_lt_of_le (by positivity) h.freq
  exact pos_of_mul_pos_right hp Real.pi_pos.le
lemma wc.angle {s : ℂ} (h : wc B N ζ) (hs : s.im < 0) :
    ζ.re * s.arg ≤ ζ.re * s.im / ‖s‖ := by
  have ht := Real.sin_le (neg_pos.mpr (Complex.arg_neg_iff.mpr hs)).le
  rw [Real.sin_neg,Complex.sin_arg] at ht
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) h.omega.le
lemma wc.zgh (h : wc B N ζ) (hx : 10000 ≤ x) :
    ζ.re * (line x (-height)).arg ≤ -(49/10)*N^2/x := by
  have ht : -height ∈ Icc (-height) 0 := ⟨le_rfl,by linarith [height_pos]⟩
  have hp : 0 < x := by linarith
  have hw : 0 < ‖line x (-height)‖ := one_pos.trans_le (vaq hx ht).1
  refine (h.angle (s:=line x (-height)) (by rw [vd]; linarith [height_pos])).trans ?_
  rw [vd,mul_neg,neg_div,neg_mul,neg_div,neg_le_neg_iff,div_le_div_iff₀ hp hw]
  calc
    _ ≤ 49/10*N^2*(1001/1000*x) := mul_le_mul_of_nonneg_left (vaq hx ht).2 (by positivity)
    _ ≤ _ := by
      unfold height
      nlinarith [mul_le_mul_of_nonneg_right h.freq hp.le,mul_nonneg (sq_nonneg N) hp.le]
private lemma vgf (hx : 0 < x) (N z : ℝ) :
    x/1000 - 49/10*N^2/x - 49/100*z^2/x - max 0 (x/2-level N z) ≤
      -(106/100)*N - x/1000 - |z|/1000 := by
  have h₁ : 136/100*N + 301/1000*|z| - 148/1000*x ≤
      49/10*N^2/x + 49/100*z^2/x := by
    rw [← add_div,le_div_iff₀ hx]
    nlinarith [sq_nonneg (490*N-68*x),sq_nonneg (980*|z|-301*x),sq_abs z]
  linarith [wfc x N z]
lemma wc.zfz (h : wc B N ζ) (hx : start N ≤ x) (z : ℝ) :
    ‖kernel N ζ z (line x (-height))‖ ≤
      Real.exp (zw B - (106/100)*N) * Real.exp (-(1/1000)*x) *
        Real.exp (-(1/1000)*|z|) := by
  have hx' := (xq h.xc).trans hx
  have ht : -height ∈ Icc (-height) 0 := ⟨le_rfl,by linarith [height_pos]⟩
  have hl := vaq hx' ht
  have hm := xcr (x:=x) h.band hl.1 (hl.2.trans (by linarith))
  refine (vej hx' ht wee N z _ hm).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₂ := h.zgh hx'
  rw [neg_mul,neg_div] at h₂
  linarith [h₂,vgf (show 0 < x by linarith) N z]
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N x t B A : ℝ} {ζ : ℂ}
lemma xbm {c : ℝ} (hc : c < 0) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) := by
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a:=0)]
  apply IntegrableOn.union
  · apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    refine ((integrableOn_congr_fun (g:=fun x => Real.exp (c * -x))
      (fun x hx => by rw [abs_of_neg (show x < 0 from hx)]) measurableSet_Iio).mpr ?_)
    exact (integrableOn_exp_mul_Ioi hc (-(0:ℝ))).comp_neg_Iio
  · exact (integrableOn_congr_fun (fun x hx => by rw [abs_of_pos (show 0 < x from hx)])
      measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi hc 0)
lemma wcg {E : Type*} [TopologicalSpace E] {s : E → ℂ} {z : E → ℝ} {u : E}
    (hs : ContinuousAt s u) (hz : ContinuousAt z u)
    (hp : 0 < (s u).re) (hd : den (level N (z u)) (s u) ≠ 0) (ζ : ℂ) :
    ContinuousAt (fun v => kernel N ζ (z v) (s v)) u := by
  have h0 : s u ≠ 0 := by intro h; rw [h,Complex.zero_re] at hp; exact hp.false
  have h₁ := hs.cpow (continuousAt_const (y:=expo ζ)) (Complex.mem_slitPlane_iff.mpr (.inl hp))
  have hc : Continuous Real.tanh := by
    rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext fun _ =>
      Real.tanh_eq_sinh_div_cosh _]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have hh : Continuous (level N) := continuous_const.add
    (Real.continuous_cosh.log (fun x => (Real.cosh_pos x).ne'))
  have h₂ := Complex.continuous_ofReal.continuousAt.comp hz
  have h₃ := Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.comp hz)
  have h₄ := Complex.continuous_ofReal.continuousAt.comp (hh.continuousAt.comp hz)
  refine ContinuousAt.div ?_ ?_ hd
  · exact (h₁.mul (((h₂.pow 2).neg.div (continuousAt_const.mul hs)
      (mul_ne_zero (by norm_num) h0)).cexp)).mul (h₃.pow 2)
  · exact continuousAt_const.add (((hs.div_const _).sub h₄).cexp)
private lemma wgi {S : Set ℝ} (hS : MeasurableSet S)
    (s : ℝ → ℂ) (hs : Continuous s)
    (hp : ∀ u ∈ S, 0 < (s u).re)
    (hd : ∀ u ∈ S, ∀ z : ℝ, den (level N z) (s u) ≠ 0)
    {f g : ℝ → ℝ} (hf : IntegrableOn f S) (hg : Integrable g)
    (h : ∀ u ∈ S, ∀ z : ℝ, ‖kernel N ζ z (s u)‖ ≤ f u * g z) :
    Integrable (Function.uncurry (fun u z => kernel N ζ z (s u)))
      ((volume.restrict S).prod volume) := by
  have hc : ContinuousOn (Function.uncurry (fun u z => kernel N ζ z (s u))) (S ×ˢ univ) :=
    fun p hp' => (wcg (s:=fun p : ℝ × ℝ => s p.1) (z:=Prod.snd)
      (hs.comp continuous_fst).continuousAt continuous_snd.continuousAt
      (hp _ hp'.1) (hd _ hp'.1 _) ζ).continuousWithinAt
  have hmeas : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hS.prod MeasurableSet.univ
  have hprod : (volume.restrict S).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  apply (Integrable.mul_prod hf hg).mono'
  · rw [hprod]; exact hc.aestronglyMeasurable hmeas
  · rw [hprod]
    exact (ae_restrict_mem hmeas).mono fun p hp' => h p.1 hp'.1 p.2
lemma wcv (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (Function.uncurry (fun x : ℝ => fun z => kernel N ζ z x))
      ((volume.restrict (Ioi (start N))).prod volume) := by
  refine wgi measurableSet_Ioi _ Complex.continuous_ofReal ?_
    (fun x _ z => wdu _ x)
    (Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num : -(1/100:ℝ) < 0) _)
      (Real.exp (zad N ζ))) (xbm (by norm_num : -(1/100:ℝ) < 0))
    (fun x hx z => ven hN (le_of_lt hx) ζ z)
  intro x hx
  rw [Complex.ofReal_re]
  exact lt_trans (by linarith [xq hN] : 0 < start N) hx
lemma xbq (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (Function.uncurry (fun t z => kernel N ζ z (line (start N) t)))
      ((volume.restrict (Ioc (-height) 0)).prod volume) := by
  have hp : 0 < start N := by linarith [xq hN]
  exact wgi measurableSet_Ioc _ (by unfold line; fun_prop)
    (fun t _ => by rw [wd]; exact hp) (fun t _ z => weq hN t z)
    (integrableOn_const (C:=2 * Real.exp (zad N ζ)) (by rw [Real.volume_Ioc]; finiteness))
    (integrable_exp_neg_mul_sq (by positivity : 0 < 49/100/start N))
    (fun _ ht z => vat hN (Ioc_subset_Icc_self ht) ζ z)
theorem vcw (hN : 10000 ≤ N) (ζ : ℂ) :
    IntervalIntegrable (fun t : ℝ => (line (start N) t)^(-1-I*ζ) *
      ve N (line (start N) t)) volume (-height) 0 := by
  have hp : 0 < start N := by linarith [xq hN]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr height_pos.le)).mpr
  exact (xbq hN ζ).integral_prod_left.congr (ae_of_all _
    fun t => (xaq N ζ (whd hp t)).symm)
theorem zey (hN : 10000 ≤ N) (ζ : ℂ) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(-1-I*ζ) * ve N x) (Ioi (start N)) := by
  refine (wcv hN ζ).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := lt_trans (by linarith [xq hN] : 0 < start N) hx
  exact (xaq N ζ (Complex.ofReal_ne_zero.mpr hp.ne')).symm
def up (F : ℂ → ℂ) (x h : ℝ) : ℂ := I * ∫ t in (-h)..0, F (line x t)
def upper (F : ℂ → ℂ) (a h : ℝ) : ℂ := up F a h + ∫ x : ℝ in Ioi a, F x
lemma zgz (hN : 10000 ≤ N) (ζ : ℂ) :
    Integrable (fun z => upper (kernel N ζ z) (start N) height) ∧
    tail N ζ (ve N) = ∫ z, upper (kernel N ζ z) (start N) height := by
  have hp : 0 < start N := by linarith [xq hN]
  have hv := xbq hN ζ
  have hr := wcv hN ζ
  have hi : Integrable (fun z => up (kernel N ζ z) (start N) height) := by
    simp only [up,intervalIntegral.integral_of_le (neg_nonpos.mpr height_pos.le)]
    exact hv.integral_prod_right.const_mul I
  have hi' : Integrable (fun z => ∫ x : ℝ in Ioi (start N), kernel N ζ z x) :=
    hr.integral_prod_right
  refine ⟨hi.add hi',?_⟩
  change (∫ t in (-height)..0, I * ((line (start N) t)^(-1-I*ζ) *
    ve N (line (start N) t))) +
    (∫ x : ℝ in Ioi (start N), (x:ℂ)^(-1-I*ζ) * ve N x) = _
  unfold upper
  rw [integral_add hi hi']
  congr 1
  · simp only [up,intervalIntegral.integral_of_le (neg_nonpos.mpr height_pos.le)]
    erw [integral_const_mul,integral_const_mul]
    exact congrArg (I * ·) ((integral_congr_ae (ae_of_all _ fun t =>
      xaq N ζ (whd hp t))).trans (integral_integral_swap hv))
  · rw [← integral_integral_swap hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact xaq N ζ (Complex.ofReal_ne_zero.mpr (hp.trans hx).ne')
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
def rect (a b h : ℝ) := Icc a b ×ℂ Icc (-h) 0
def loop (F : ℂ → ℂ) (a b h : ℝ) : ℂ :=
  up F a h + (∫ x in a..b, F (line x 0)) -
    (∫ x in a..b, F (line x (-h))) - up F b h
variable {a b h x t : ℝ} {p : ℂ} {F H : ℂ → ℂ}
lemma zbb (hab : a ≤ b) (hh : 0 ≤ h) (hF : DifferentiableOn ℂ F (rect a b h)) :
    loop F a b h = 0 := by
  have hrect : DifferentiableOn ℂ F
      ([[(line a 0).re,(line b (-h)).re]] ×ℂ [[(line a 0).im,(line b (-h)).im]]) := by
    rw [wd,wd,vd,vd,uIcc_of_le hab,uIcc_of_ge (neg_nonpos.mpr hh)]
    exact hF
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (line a 0)
    (line b (-h)) hrect
  simp only [wd,vd,smul_eq_mul,intervalIntegral.integral_symm (-h) 0] at he
  have he' : ((∫ x in a..b, F (line x 0)) - (∫ x in a..b, F (line x (-h))) +
      I * (-(∫ t in -h..0, F (line b t)))) - I * (-(∫ t in -h..0, F (line a t))) = 0 := he
  unfold loop up
  linear_combination he'
lemma zai (x : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
lemma vbd (x t : ℝ) : HasDerivAt (line x) I t := by
  have h := ((zai t).mul_const I).const_add (x:ℂ); simp only [one_mul] at h; exact h
private lemma vfj (ht : t ≠ p.im) (a b : ℝ) :
    (∫ x in a..b, (line x t-p)⁻¹) = Complex.log (line b t-p) - Complex.log (line a t-p) := by
  have hn (u : ℝ) : (line u t-p).im ≠ 0 := by
    rw [Complex.sub_im,vd]; exact sub_ne_zero.mpr ht
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => Complex.log (line x t-p)) (fun x _ => ?_) ?_
  · have hg : HasDerivAt (fun x => line x t - p) 1 x :=
      ((zai x).add_const _).sub_const _
    simpa only [one_div] using hg.clog_real (Complex.mem_slitPlane_iff.mpr (.inr (hn x)))
  · have hc : Continuous (fun x => line x t - p) := by unfold line; fun_prop
    exact (hc.inv₀ (fun u h => hn u (by rw [h,Complex.zero_im]))).intervalIntegrable _ _
private lemma viu (hx : p.re < x) (h : ℝ) :
    up (fun z => (z-p)⁻¹) x h =
      Complex.log (line x 0-p) - Complex.log (line x (-h)-p) := by
  have hp (u : ℝ) : 0 < (line x u-p).re := by rw [Complex.sub_re,wd]; linarith
  unfold up
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => Complex.log (line x t-p)) (fun t _ => ?_) ?_
  · simpa only [div_eq_mul_inv] using ((vbd x t).sub_const p).clog_real
      (Complex.mem_slitPlane_iff.mpr (.inl (hp t)))
  · have hc : Continuous (fun t => line x t - p) := by unfold line; fun_prop
    exact ((hc.inv₀ (fun t he => (hp t).ne (by rw [he,Complex.zero_re]))).intervalIntegrable
      _ _).const_mul _
private lemma inv_left (hx : x < p.re) (h : ℝ) :
    up (fun z => (z-p)⁻¹) x h =
      Complex.log (p-line x 0) - Complex.log (p-line x (-h)) := by
  have hp (u : ℝ) : 0 < (p-line x u).re := by rw [Complex.sub_re,wd]; linarith
  unfold up
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => Complex.log (p-line x t)) (fun t _ => ?_) ?_
  · have he := ((vbd x t).const_sub p).clog_real
      (Complex.mem_slitPlane_iff.mpr (.inl (hp t)))
    rw [div_eq_mul_inv,← neg_sub (line x t) p,inv_neg,neg_mul_neg] at he
    exact he
  · have hc : Continuous (fun t => line x t - p) := by unfold line; fun_prop
    refine ((hc.inv₀ ?_).intervalIntegrable _ _).const_mul _
    intro t he
    exact (hp t).ne (by rw [sub_eq_zero.mp he,sub_self,Complex.zero_re])
private lemma vfx {z : ℂ} (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
private lemma zfv {z : ℂ} (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
lemma zih (ha : a < p.re) (hb : p.re < b) (hl : -h < p.im) (hu : p.im < 0) :
    loop (fun z => (z-p)⁻¹) a b h = -2 * π * I := by
  have h₁ : 0 < (line a 0-p).im := by rw [Complex.sub_im,vd]; linarith
  have h₂ : (line a (-h)-p).im < 0 := by rw [Complex.sub_im,vd]; linarith
  rw [loop,inv_left ha,viu hb,vfj hu.ne',vfj hl.ne,
    ← neg_sub (line a 0) p,← neg_sub (line a (-h)) p,vfx h₁,zfv h₂]
  ring
private lemma zbr {c : ℂ} (hH : ContinuousOn H (rect a b h))
    (he : ∀ z ∈ rect a b h, z ≠ p → F z = H z + c * (z-p)⁻¹)
    {u v : ℝ} (γ : ℝ → ℂ) (hc : Continuous γ)
    (hγ : ∀ t ∈ [[u,v]], γ t ∈ rect a b h ∧ γ t ≠ p) :
    (∫ t in u..v, F (γ t)) = (∫ t in u..v, H (γ t)) +
      c * ∫ t in u..v, (γ t-p)⁻¹ := by
  have h₁ : IntervalIntegrable (fun t => H (γ t)) volume u v :=
    (hH.comp hc.continuousOn fun t ht => (hγ t ht).1).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t => c * (γ t-p)⁻¹) volume u v :=
    (((hc.sub continuous_const).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (hγ t ht).2)).intervalIntegrable).const_mul _
  calc
    _ = ∫ t in u..v, H (γ t) + c * (γ t-p)⁻¹ :=
      intervalIntegral.integral_congr (fun t ht => he _ (hγ t ht).1 (hγ t ht).2)
    _ = _ := by rw [intervalIntegral.integral_add h₁ h₂]; erw [intervalIntegral.integral_const_mul]
private lemma vhh {c : ℂ} (ha : a < p.re) (hb : p.re < b) (hl : -h < p.im)
    (hu : p.im < 0) (hH : ContinuousOn H (rect a b h))
    (he : ∀ z ∈ rect a b h, z ≠ p → F z = H z + c * (z-p)⁻¹) :
    loop F a b h = loop H a b h + c * loop (fun z => (z-p)⁻¹) a b h := by
  have hor (y : ℝ) (hy : y ∈ Icc (-h) 0) (hne : y ≠ p.im) :
      ∀ t ∈ [[a,b]], line t y ∈ rect a b h ∧ line t y ≠ p := by
    rw [uIcc_of_le (ha.trans hb).le]
    intro t ht
    refine ⟨by simp only [rect,Complex.mem_reProdIm,wd,vd]; exact ⟨ht,hy⟩,?_⟩
    exact fun he => hne (by rw [← vd t y,he])
  have ver (x : ℝ) (hx : x ∈ Icc a b) (hne : x ≠ p.re) :
      ∀ t ∈ [[-h,0]], line x t ∈ rect a b h ∧ line x t ≠ p := by
    rw [uIcc_of_le (hl.trans hu).le]
    intro t ht
    refine ⟨by simp only [rect,Complex.mem_reProdIm,wd,vd]; exact ⟨hx,ht⟩,?_⟩
    exact fun he => hne (by rw [← wd x t,he])
  have hab := (ha.trans hb).le
  have hh := (hl.trans hu).le
  have top := zbr hH he _ (by unfold line; fun_prop)
    (hor 0 ⟨hh,le_rfl⟩ hu.ne')
  have bot := zbr hH he _ (by unfold line; fun_prop)
    (hor (-h) ⟨le_rfl,hh⟩ hl.ne)
  have left := zbr hH he _ (by unfold line; fun_prop)
    (ver a ⟨le_rfl,hab⟩ ha.ne)
  have right := zbr hH he _ (by unfold line; fun_prop)
    (ver b ⟨hab,le_rfl⟩ hb.ne')
  unfold loop up
  rw [top,bot,left,right]
  ring
theorem wdi {G : ℂ → ℂ} (ha : a < p.re) (hb : p.re < b)
    (hl : -h < p.im) (hu : p.im < 0)
    (hF : DifferentiableOn ℂ F (rect a b h)) (hG : DifferentiableOn ℂ G (rect a b h))
    (h₀ : G p = 0) (hd : deriv G p ≠ 0) (hn : ∀ z ∈ rect a b h, z ≠ p → G z ≠ 0) :
    loop (fun z => F z / G z) a b h = F p / deriv G p * (-2 * π * I) := by
  have hp : rect a b h ∈ 𝓝 p := by
    exact mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      (show p ∈ Ioo a b ×ℂ Ioo (-h) 0 from ⟨⟨ha,hb⟩,hl,hu⟩))
      (fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩)
  have h₁ : ∀ z ∈ rect a b h, dslope G p z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z p with rfl|hne
    · rwa [dslope_same]
    rw [dslope_of_ne G hne,slope_def_field,h₀,sub_zero]
    exact div_ne_zero (hn z hz hne) (sub_ne_zero.mpr hne)
  let U := fun z => F z / dslope G p z
  have hU : DifferentiableOn ℂ U (rect a b h) :=
    hF.div ((Complex.differentiableOn_dslope hp).mpr hG) h₁
  have hV := (Complex.differentiableOn_dslope hp).mpr hU
  have he (z : ℂ) (hz : z ∈ rect a b h) (hne : z ≠ p) :
      F z / G z = dslope U p z + (F p / deriv G p) * (z-p)⁻¹ := by
    rw [dslope_of_ne _ hne,slope_def_field]
    unfold U
    rw [dslope_of_ne _ hne,slope_def_field,h₀,sub_zero,dslope_same]
    have hz' := hn z hz hne
    have hzp := sub_ne_zero.mpr hne
    field_simp
    ring
  rw [vhh ha hb hl hu hV.continuousOn he,zih ha hb hl hu,
    zbb (ha.trans hb).le (by linarith) hV,zero_add]
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {a h c C : ℝ} {F : ℂ → ℂ}
lemma vbr {f : ℝ → ℂ} (ha : 0 ≤ a) (hc : c < 0) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ioi a))
    (hb : ∀ x : ℝ, a ≤ x → ‖f x‖ ≤ C * Real.exp (c*x)) :
    IntegrableOn f (Ioi a) ∧ ‖∫ x : ℝ in Ioi a, f x‖ ≤ C / -c := by
  have hi := Integrable.const_mul (integrableOn_exp_mul_Ioi hc a) C
  have hm : ∀ᵐ x : ℝ ∂volume.restrict (Ioi a), ‖f x‖ ≤ C * Real.exp (c*x) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => hb x (le_of_lt hx))
  refine ⟨hi.mono' (hf.aestronglyMeasurable measurableSet_Ioi) hm,
    (norm_integral_le_of_norm_le hi hm).trans ?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hc,neg_div,← div_neg,mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le ha))) (by linarith)
lemma vcs (hh : 0 ≤ h) (hc : c < 0)
    (hb : ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc (-h) 0, ‖F (line x t)‖ ≤ C * Real.exp (c*x)) :
    Tendsto (fun x => up F x h) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => C * Real.exp (c*x) * |0 - -h|) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Real.exp (c*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    simpa using (ht.const_mul C).mul_const |0 - -h|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hb] with x hx
  rw [up,norm_mul,Complex.norm_I,one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le (neg_nonpos.mpr hh)]
  exact fun t ht => hx t (Ioc_subset_Icc_self ht)
def zay (F : ℂ → ℂ) (a h : ℝ) := ∫ x : ℝ in Ioi a, F (line x (-h))
theorem shift {P : ℂ} (ht : IntegrableOn (fun x : ℝ => F x) (Ioi a))
    (hb : IntegrableOn (fun x : ℝ => F (line x (-h))) (Ioi a))
    (hc : Tendsto (fun b => up F b h) atTop (𝓝 0))
    (hl : ∀ᶠ b : ℝ in atTop, loop F a b h = P) :
    upper F a h = zay F a h + P := by
  have h₁ := (intervalIntegral_tendsto_integral_Ioi a ht tendsto_id).const_add (up F a h)
  have h₂ := ((intervalIntegral_tendsto_integral_Ioi a hb tendsto_id).add hc).add_const P
  rw [add_zero] at h₂
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [hl] with b he
  simp only [loop,zk] at he
  simp only [id_eq]
  linear_combination he
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Mellin
open Metric
open Complex (I)
variable {a b c C D x y t r β T : ℝ} {F : ℂ → ℂ}
def dir (β : ℝ) : ℂ := 1 - (β:ℂ)*I
def vag (β x : ℝ) : ℂ := line x (-(β*x))
def bent (F : ℂ → ℂ) (β x : ℝ) : ℂ := F (vag β x) * dir β
def corner (F : ℂ → ℂ) (β x : ℝ) : ℂ := up F x (β*x)
def vax (F : ℂ → ℂ) (β x : ℝ) : Prop :=
  ∃ r : ℝ, |β*x| < r ∧ DifferentiableOn ℂ F (ball (x:ℂ) r)
lemma xcx (β x : ℝ) : HasDerivAt (vag β) (dir β) x := by
  have he : vag β = fun y : ℝ => dir β * (y:ℂ) := by
    ext1 y
    simp only [vag,line,dir,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  rw [he]
  simpa only [mul_one] using (zai x).const_mul (dir β)
lemma vbz (x t : ℝ) : dist (line x t) (x:ℂ) = |t| := by
  simp [dist_eq_norm,line]
lemma zig (hy : dist (y:ℂ) (x:ℂ) + |β*y| < r)
    (ht : t ∈ uIcc (-(β*y)) 0) : line y t ∈ ball (x:ℂ) r := by
  have ht' : |t| ≤ |β*y| := by
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonpos h.2, abs_of_nonneg (show 0 ≤ β*y by linarith [h.1,h.2])]
      linarith [h.1]
    · rw [abs_of_nonneg h.1, abs_of_nonpos (show β*y ≤ 0 by linarith [h.1,h.2])]
      exact h.2
  refine (dist_triangle _ (y:ℂ) _).trans_lt ?_
  rw [vbz]
  linarith
lemma vax.deriv (hF : vax F β x) :
    HasDerivAt (corner F β) (F x - bent F β x) x := by
  obtain ⟨r, hr, hd⟩ := hF
  obtain ⟨G,hG⟩ := hd.isExactOn_ball
  have hx : (x:ℂ) ∈ ball (x:ℂ) r := mem_ball_self ((abs_nonneg _).trans_lt hr)
  have hy : vag β x ∈ ball (x:ℂ) r := by
    rw [mem_ball, vag, vbz,abs_neg]
    exact hr
  refine ((hG _ hx).comp_ofReal.sub ((hG _ hy).comp x (xcx β x))).congr_of_eventuallyEq ?_
  have hc : Continuous (fun y : ℝ => dist (y:ℂ) (x:ℂ) + |β*y|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simpa using hr : dist (x:ℂ) (x:ℂ) + |β*x| < r))] with y hy'
  have hm : MapsTo (line y) (uIcc (-(β*y)) 0) (ball (x:ℂ) r) :=
    fun _ ht => zig hy' ht
  change I * (∫ t in -(β*y)..0, F (line y t)) = G y - G (line y (-(β*y)))
  rw [mul_comm]
  erw [← intervalIntegral.integral_mul_const]
  have hi : IntervalIntegrable (F ∘ line y) volume (-(β*y)) 0 := (hd.continuousOn.comp
    (f:=line y) (by unfold line; fun_prop) hm).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (hG _ (hm ht)).comp t (vbd y t)) (hi.mul_const I)
  simpa only [Function.comp_apply,zk] using he
lemma vax.top (hF : vax F β x) : ContinuousAt (fun y : ℝ => F y) x := by
  obtain ⟨r, hr, hd⟩ := hF
  exact (hd.differentiableAt (ball_mem_nhds _ ((abs_nonneg _).trans_lt hr))).continuousAt.comp
    (f:=Complex.ofReal) (Complex.continuous_ofReal.continuousAt)
lemma vax.wic (hF : vax F β x) : ContinuousAt (bent F β) x := by
  obtain ⟨r, hr, hd⟩ := hF
  have hy : vag β x ∈ ball (x:ℂ) r := by
    rw [mem_ball, vag, vbz,abs_neg]
    exact hr
  exact ((hd.differentiableAt (isOpen_ball.mem_nhds hy)).continuousAt.comp
    (xcx β x).continuousAt).mul continuousAt_const
lemma vca (hab : a ≤ b) (hF : ∀ x ∈ Icc a b, vax F β x) :
    (∫ x : ℝ in a..b, F x) - ∫ x in a..b, bent F β x =
      corner F β b - corner F β a := by
  rw [← uIcc_of_le hab] at hF
  have ht : ContinuousOn (fun x : ℝ => F x) (uIcc a b) :=
    fun x hx => (hF x hx).top.continuousWithinAt
  have hb : ContinuousOn (bent F β) (uIcc a b) :=
    fun x hx => (hF x hx).wic.continuousWithinAt
  rw [← intervalIntegral.integral_sub ht.intervalIntegrable hb.intervalIntegrable]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hF x hx).deriv)
    (ht.sub hb).intervalIntegrable
lemma veu (hh : 0 ≤ r) (hF : ∀ t ∈ Icc (-r) 0, ‖F (line x t)‖ ≤ C) :
    ‖up F x r‖ ≤ C * r := by
  rw [up,norm_mul,Complex.norm_I,one_mul]
  have hb : ∀ t ∈ uIoc (-r) 0, ‖F (line x t)‖ ≤ C := by
    rw [uIoc_of_le (neg_nonpos.mpr hh)]
    exact fun t ht => hF t (Ioc_subset_Icc_self ht)
  simpa only [zero_sub,neg_neg,abs_of_nonneg hh] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb
theorem xhs (hT : 0 < T) (hβ : 0 ≤ β) (hD : 0 ≤ D)
    (hF : ∀ x ∈ Ioc 0 T, vax F β x)
    (hb : ∀ x ∈ Ioc 0 T, ∀ t ∈ Icc (-(β*x)) 0, ‖F (line x t)‖ ≤ C)
    (hd : ∀ x ∈ Ioc 0 T, ‖bent F β x‖ ≤ D) :
    IntegrableOn (fun x : ℝ => F x) (Ioc 0 T) ∧
     ‖(∫ x : ℝ in Ioc 0 T, F x) - corner F β T‖ ≤ D*T := by
  have hr (x : ℝ) (hx : x ∈ Ioc 0 T) : ‖F x‖ ≤ C := by
    simpa only [zk] using hb x hx 0
      ⟨neg_nonpos.mpr (mul_nonneg hβ hx.1.le),le_rfl⟩
  have hc : ContinuousOn (fun x : ℝ => F x) (Ioc 0 T) :=
    fun x hx => (hF x hx).top.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => F x) (Ioc 0 T) :=
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono'
      (hc.aestronglyMeasurable measurableSet_Ioc) ((ae_restrict_mem measurableSet_Ioc).mono hr)
  refine ⟨hi, ?_⟩
  have hc' : Continuous (fun a : ℝ => C*a + D*T + C*(β*a)) := by fun_prop
  have hl : Tendsto (fun a : ℝ => C*a + D*T + C*(β*a)) (𝓝[>] 0) (𝓝 (D*T)) := by
    simpa only [mul_zero,zero_add,add_zero] using
      (hc'.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)]
    with a ha haT
  change 0 < a at ha
  change a < T at haT
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_right haT.le))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le haT.le).mpr
    (hi.mono_set (Ioc_subset_Ioc_left ha.le))
  have he := vca haT.le (F:=F) (β:=β)
    (fun x hx => hF x ⟨ha.trans_le hx.1,hx.2⟩)
  have he' : (∫ x : ℝ in Ioc 0 T, F x) - corner F β T =
      (∫ x : ℝ in 0..a, F x) + (∫ x in a..T, bent F β x) - corner F β a := by
    rw [← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linear_combination he
  have hi₃ : ‖∫ x : ℝ in 0..a, F x‖ ≤ C*a := by
    simpa only [sub_zero,abs_of_pos ha] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=fun x : ℝ => F x) (a:=0) (b:=a) (C:=C)
        (by rw [uIoc_of_le ha.le]; exact fun x hx => hr x ⟨hx.1,hx.2.trans haT.le⟩)
  have hi₄ : ‖∫ x in a..T, bent F β x‖ ≤ D*T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hD)
    · rw [uIoc_of_le haT.le]
      exact fun x hx => hd x ⟨ha.trans hx.1,hx.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr haT.le)]
      linarith
  rw [he']
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hi₃ hi₄))
    (veu (mul_nonneg hβ ha.le) (hb a ⟨ha,haT.le⟩)))
theorem xgx (hT : 0 ≤ T) (hβ : 0 ≤ β) (hc : c < 0) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ x : ℝ, T ≤ x → vax F β x)
    (hb : ∀ x : ℝ, T ≤ x → ∀ t ∈ Icc (-(β*x)) 0, ‖F (line x t)‖ ≤ C * Real.exp (c*x))
    (hd : ∀ x : ℝ, T ≤ x → ‖bent F β x‖ ≤ D * Real.exp (c*x)) :
    IntegrableOn (fun x : ℝ => F x) (Ioi T) ∧ ‖upper F T (β*T)‖ ≤ D / -c := by
  have hr (x : ℝ) (hx : T ≤ x) : ‖F x‖ ≤ C * Real.exp (c*x) := by
    simpa only [zk] using hb x hx 0
      ⟨neg_nonpos.mpr (mul_nonneg hβ (hT.trans hx)),le_rfl⟩
  have hi := (vbr hT hc hC (f:=fun x : ℝ => F x)
    (fun x hx => (hF x (le_of_lt hx)).top.continuousWithinAt) hr).1
  obtain ⟨hj, hm⟩ := vbr hT hc hD (f:=bent F β)
    (fun x hx => (hF x (le_of_lt hx)).wic.continuousWithinAt) hd
  have hl : Tendsto (corner F β) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x * Real.exp (c*x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_neg] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-c) (neg_pos.mpr hc)
    have ht' : Tendsto (fun x : ℝ => C*β*(x*Real.exp (c*x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (C*β)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
    filter_upwards [eventually_ge_atTop T] with x hx
    exact (veu (mul_nonneg hβ (hT.trans hx)) (hb x hx)).trans_eq (by ring)
  have he : upper F T (β*T) = ∫ x : ℝ in Ioi T, bent F β x := by
    have h₁ := (intervalIntegral_tendsto_integral_Ioi T hi tendsto_id).const_add (corner F β T)
    have h₂ := (intervalIntegral_tendsto_integral_Ioi T hj tendsto_id).add hl
    rw [add_zero] at h₂
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    filter_upwards [eventually_ge_atTop T] with b hb'
    simp only [id_eq]
    linear_combination vca hb' (F:=F) (β:=β) (fun x hx => hF x hx.1)
  exact ⟨hi,he.symm ▸ hm⟩
end Mellin
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Mellin
open Metric
open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
def zr (N : ℝ) := height / start N
structure Tilt (C K N : ℝ) (ζ : ℂ) : Prop where
  xc : 16 ≤ C
  level : 10000 ≤ N
  flat : zr N ≤ 1/20
  angle : zr N ≤ π/(C+10*Real.log C)/4
  re : 9/10 * (N^2 / π) ≤ ζ.re
  im : |ζ.im| ≤ K
lemma vek (hC : 16 ≤ C) (K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re-N^2/π| ≤ K → |ζ.im| ≤ K → Tilt C K N ζ := by
  have ha : Tendsto start atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have hb : Tendsto zr atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hC' : 0 < C+10*Real.log C := by linarith [Real.log_nonneg (show 1 ≤ C by linarith)]
  have hc : Tendsto (fun N : ℝ => N^2/π) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const Real.pi_pos
  filter_upwards [eventually_ge_atTop (10000:ℝ),
    hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)),
    hb.eventually (gt_mem_nhds (show 0 < π/(C+10*Real.log C)/4 by positivity)),
    hc.eventually (eventually_ge_atTop (10*K))] with N hn hf ha' hx
  exact fun ζ hr hi =>
    ⟨hC,hn,hf.le,ha'.le,by linarith [(abs_le.mp hr).1],hi⟩
namespace Tilt
lemma xl (h : Tilt C K N ζ) : 0 < N := by linarith [h.level]
lemma xed (h : Tilt C K N ζ) : 1 ≤ start N := by unfold start; linarith [h.level]
lemma xo (h : Tilt C K N ζ) : 0 < start N := by linarith [h.xed]
lemma pos (h : Tilt C K N ζ) : 0 < zr N := div_pos height_pos h.xo
lemma wcd (h : Tilt C K N ζ) : zr N * start N = height :=
  div_mul_cancel₀ _ h.xo.ne'
lemma wib (h : Tilt C K N ζ) : 0 < ζ.re := lt_of_lt_of_le (by have := h.xl; positivity) h.re
lemma xid (h : Tilt C K N ζ) : ‖dir (zr N)‖ ≤ 2 := by
  refine (norm_sub_le (1:ℂ) _).trans ?_
  simp only [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]
  linarith [h.flat]
lemma vhw (h : Tilt C K N ζ) (hx : 0 < x)
    (hs : s ∈ ball (x:ℂ) (2*zr N*x)) : zb C s ∧ s.re < 11*x/10 := by
  rw [mem_ball,dist_eq_norm] at hs
  have ha := (Complex.abs_re_le_norm _).trans_lt hs
  have hb := (Complex.abs_im_le_norm _).trans_lt hs
  rw [Complex.sub_re,Complex.ofReal_re] at ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hb
  have ht := mul_le_mul_of_nonneg_right h.flat hx.le
  have hr := abs_lt.mp ha
  refine ⟨⟨h.xc,by linarith [hr.1],?_⟩,by linarith [hr.2]⟩
  have hu : 4*zr N ≤ π/(C+10*Real.log C) := by linarith [h.angle]
  refine hb.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by linarith [hr.1])))
  nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*s.re by linarith [hr.1]) h.pos.le]
lemma wdk (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ∈ Icc (-(zr N*x)) 0) :
    zb C (line x t) := by
  apply (h.vhw hx ?_).1
  rw [mem_ball,vbz,abs_of_nonpos ht.2]
  nlinarith [ht.1,mul_pos h.pos hx]
lemma zfj (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ≤ 0) :
    ζ.re * (line x t).arg ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos h.wib.le ?_
  rcases ht.eq_or_lt with rfl | ht'
  · rw [zk, Complex.arg_ofReal_of_nonneg hx.le]
  · exact (Complex.arg_neg_iff.mpr (by simpa only [vd] using ht')).le
lemma wii (h : Tilt C K N ζ) (hx : 0 < x) :
    ζ.re * (vag (zr N) x).arg ≤ -5*N/2 := by
  have ha : (vag (zr N) x).arg < 0 := by
    rw [Complex.arg_neg_iff,vag,vd]
    exact neg_neg_of_pos (mul_pos h.pos hx)
  have hb : 9/10 * zr N ≤ -(vag (zr N) x).arg := by
    refine le_trans ?_ (Real.sin_le (neg_nonneg.mpr ha.le))
    rw [Real.sin_neg,Complex.sin_arg,vag,vd,neg_div,neg_neg]
    have hnorm : 0 < ‖line x (-(zr N*x))‖ :=
      lt_of_lt_of_le (by simpa only [wd] using hx :
        0 < (line x (-(zr N*x))).re) (Complex.re_le_norm _)
    rw [le_div_iff₀ hnorm,mul_comm (9/10:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    have hu := norm_add_le (x:ℂ) (((-(zr N*x):ℝ):ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hx.le,
      norm_neg,Real.norm_of_nonneg (mul_pos h.pos hx).le] at hu
    unfold line
    linarith [mul_le_mul_of_nonneg_right h.flat hx.le]
  have hn := h.xl
  have he : 9/10 * (N^2/π) * (9/10*zr N) = 27*N/10 := by
    unfold zr height start
    field_simp
    ring
  have hu := mul_le_mul h.re hb (by have := h.pos; positivity) h.wib.le
  linarith
end Tilt
end Mellin
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Mellin
open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {j : ℕ} {L : ℝ}
lemma xaw (ζ : ℂ) (hp : 0 < s.re) (hF : AnalyticAt ℂ F s) :
    AnalyticAt ℂ (wb ζ F) s :=
  (xbo hp _).mul hF
lemma zcc (hs : 0 < ‖s‖) (ζ : ℂ) (j : ℕ)
    (hF : ‖F s‖ ≤ L * ‖s‖^j) :
    ‖wb ζ F s‖ ≤
      L * Real.exp (Real.log ‖s‖ * (ζ.im - 1 + j) + ζ.re * s.arg) := by
  rw [wb,norm_mul]
  refine (mul_le_mul_of_nonneg_left hF (norm_nonneg _)).trans_eq ?_
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hs),Complex.norm_exp,Complex.mul_re,
    Complex.log_re,Complex.log_im]
  have he : ‖s‖^j = Real.exp ((j:ℝ)*Real.log ‖s‖) := by
    rw [Real.exp_nat_mul,Real.exp_log hs]
  rw [he,mul_left_comm,← Real.exp_add]
  congr 2
  simp
  ring
lemma xfa (hL : 0 ≤ L) (hs : 0 < ‖s‖) (hl : ‖s‖ ≤ 1)
    (hζ : |ζ.im| ≤ K) (hj : K+1 ≤ (j:ℝ)) (hF : ‖F s‖ ≤ L * ‖s‖^j) :
    ‖wb ζ F s‖ ≤ L * Real.exp (ζ.re * s.arg) := by
  refine (zcc hs ζ j hF).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL)
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hs.le hl) (by linarith [(abs_le.mp hζ).1]))
lemma zbh (hL : 0 ≤ L) (hl : 1 ≤ ‖s‖) (hu : ‖s‖ ≤ 2*x)
    (hζ : |ζ.im| ≤ K) (hF : ‖F s‖ ≤ L * ‖s‖) :
    ‖wb ζ F s‖ ≤ L * Real.exp (zw K + x/1000 + ζ.re * s.arg) := by
  have h0 : 0 < ‖s‖ := by linarith
  have h : 0 < |K|+1 := by positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < ‖s‖/(8000*(|K|+1)) by positivity)
  rw [Real.log_div h0.ne' (by positivity)] at ht
  have h₁ : (|K|+1) * (‖s‖/(8000*(|K|+1))) = ‖s‖/8000 := by field_simp
  refine (zcc h0 ζ 1 (F:=F) (L:=L) (by simpa using hF)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ le_rfl)) hL)
  calc
    _ ≤ Real.log ‖s‖ * (|K|+1) := mul_le_mul_of_nonneg_left
      (by push_cast; linarith [(abs_le.mp hζ).2,le_abs_self K]) (Real.log_nonneg hl)
    _ ≤ _ := by
      unfold zw
      linarith [mul_le_mul_of_nonneg_left ht h.le]
lemma vgd (K : ℝ) : 0 ≤ zw K :=
  mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg K]))
namespace Tilt
lemma vin (h : Tilt C K N ζ) (hx : 0 < x)
    (hF : ∀ s : ℂ, zb C s → s.re < 11*x/10 → AnalyticAt ℂ F s) :
    vax (wb ζ F) (zr N) x := by
  refine ⟨2*zr N*x, ?_, fun s hs => ?_⟩
  · rw [abs_of_pos (mul_pos h.pos hx)]
    nlinarith [mul_pos h.pos hx]
  · obtain ⟨h₁, h₂⟩ := h.vhw hx hs
    exact (xaw ζ h₁.pos (hF s h₁ h₂)).differentiableAt.differentiableWithinAt
lemma xhd (h : Tilt C K N ζ) (hx : 0 < x) (ht : t ∈ Icc (-(zr N*x)) 0)
    (hL : 0 ≤ L)
    (hF : ∀ s : ℂ, zb C s → s.re = x → ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg)) :
    ‖F (line x t)‖ ≤ L := by
  exact (hF _ (h.wdk hx ht) (wd _ _)).trans
    (mul_le_of_le_one_right hL (Real.exp_le_one_iff.mpr (h.zfj hx ht.2)))
lemma vhc (h : Tilt C K N ζ) (hx : 0 < x) (hL : 0 ≤ L)
    (hF : ∀ s : ℂ, zb C s → s.re = x → ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg)) :
    ‖bent F (zr N) x‖ ≤ 2*L * Real.exp (-5*N/2) := by
  have hs := h.wdk hx (left_mem_Icc.mpr (neg_nonpos.mpr (mul_pos h.pos hx).le))
  have hu := hF _ hs (wd _ _)
  rw [bent,norm_mul,mul_comm, mul_assoc]
  exact mul_le_mul h.xid (hu.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h.wii hx)) hL)) (norm_nonneg _) (by norm_num)
end Tilt
end Mellin
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d} {j : ℕ}
def zaj (d C : ℝ) := 2 * (d+(4*C+1)*d)^2 * C
def wbn (k : ℕ) (d C : ℝ) :=
  (zaj d C + za.vc * 2^4 * C) * d^k
def wap (k : ℕ) (d C K : ℝ) := wbn k d C * Real.exp (zw K)
namespace va
lemma xbc (h : p.va C N) : 0 ≤ zaj d C := by
  have := h.vr
  unfold zaj
  positivity
lemma zgc (h : p.va C N) : zaj d C ≤ wbn k d C := by
  have := za.vh
  have := h.vr
  refine (le_add_of_nonneg_right (by positivity :
    0 ≤ za.vc * 2^4 * C)).trans ?_
  exact le_mul_of_one_le_right (by have := h.xbc; positivity)
    (one_le_pow₀ p.radius)
lemma xdf (h : p.va C N) : 0 ≤ wbn k d C :=
  h.xbc.trans h.zgc
lemma wav (h : p.va C N) (K : ℝ) : 0 ≤ wap k d C K :=
  mul_nonneg h.xdf (Real.exp_pos _).le
lemma vfh (h : p.va C N) (hs : zb C s) (ht : s.re < 7*N/4) :
    ‖p.vb N s‖ ≤ zaj d C * ‖s‖ := by
  have hR := (h.right.zv hs).mono (show 2*C ≤ 4*C+1 by linarith [h.vr])
  have hu := (h.xel hs ht).zbl hR hs.pos hs.norm_le
    (by linarith [p.radius] : 0 ≤ d) h.vbc h.xap
  have hv := h.diff.trans (mul_le_of_le_one_right h.vr.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.xl.le)))
  refine hu.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  unfold zaj
  ring
lemma wie (h : p.va C N) (hs : zb C s) (ht : s.re < 7*N/4) (hl : ‖s‖ ≤ 1)
    (hj : 2*j ≤ k) :
    ‖p.vb N s‖ ≤ wbn k d C * N^4 * ‖s‖^j := by
  have hn := h.xl
  have hc := h.vr
  have hd' : 0 < d := by linarith [p.radius]
  have he := za.vh
  have hv := h.xbc
  let L := za.vc * 2^4 * C
  have hL : 0 < L := by unfold L; positivity
  have hm : ‖p.vb N s‖ ≤ (zaj d C + L) * N^4 * (√‖s‖*d)^k := by
    rcases le_total (√‖s‖*d) 1 with hd|hd
    · have hl' := (h.xel hs ht).mono
        (show 4*C+1 ≤ 2*(N+C) by linarith [h.level,h.xc])
      have hr' := (h.right.zv hs).mono (show 2*C ≤ 2*(N+C) by linarith)
      refine (h.xfj hs.pos hs.norm_le hl' hr' hd).trans ?_
      calc
        _ ≤ za.vc * (2*N)^4 * (√‖s‖*d)^k * C :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn.le)))
            (by positivity)
        _ = L * N^4 * (√‖s‖*d)^k := by unfold L; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hv
    · have hu := (h.vfh hs ht).trans (mul_le_of_le_one_right hv hl)
      exact hu.trans ((le_add_of_nonneg_right hL.le).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=4) h.N_ge)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd))))
  have hg := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hl) hj
  rw [pow_mul,Real.sq_sqrt (norm_nonneg _)] at hg
  rw [mul_pow] at hm
  calc
    _ ≤ _ := hm
    _ ≤ (zaj d C + L) * N^4 * (‖s‖^j*d^k) := by gcongr
    _ = _ := by unfold wbn L; ring
lemma zgx (h : p.va C N) (hk : 2*(K+2) < (k:ℝ))
    (hζ : |ζ.im| ≤ K) (hs : zb C s) (ht : s.re ≤ start N) :
    ‖Mellin.wb ζ (p.vb N) s‖ ≤
      wap k d C K * N^4 * Real.exp (N/100) * Real.exp (ζ.re * s.arg) := by
  have ht' : s.re < 7*N/4 := by unfold start at ht; linarith [h.xl]
  have hL := h.xdf
  have hn := h.xl
  have he : 1 ≤ Real.exp (N/100) := Real.one_le_exp_iff.mpr (by positivity)
  rcases le_total ‖s‖ 1 with hl|hl
  · let j := ⌈K+1⌉₊
    have hj : 2*j ≤ k := by
      have htj := Nat.ceil_lt_add_one (show 0 ≤ K+1 by linarith [abs_nonneg ζ.im])
      have hj' : (2:ℝ)*j ≤ k := by unfold j; linarith
      exact_mod_cast hj'
    have hu := xfa (mul_nonneg hL (by positivity)) hs.norm_pos hl hζ
      (Nat.le_ceil _) (h.wie hs ht' hl hj)
    refine hu.trans (mul_le_mul_of_nonneg_right
      (le_trans ?_ (le_mul_of_one_le_right
        (mul_nonneg (h.wav K) (by positivity)) he)) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hL (Real.one_le_exp_iff.mpr (vgd K))) (by positivity)
  · have hu := zbh h.xbc hl hs.norm_le hζ (h.vfh hs ht')
    rw [Real.exp_add,Real.exp_add,← mul_assoc,← mul_assoc] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by unfold start at ht; linarith))
      (by positivity) (mul_nonneg (h.wav K) (by positivity))
    exact (mul_le_mul_of_nonneg_right h.zgc (by positivity)).trans
      (le_mul_of_one_le_right (h.wav K) (one_le_pow₀ h.N_ge))
lemma segment (h : p.va C N) (hk : 2*(K+2) < (k:ℝ)) (hζ : Tilt C K N ζ) :
    IntegrableOn (fun x : ℝ => Mellin.wb ζ (p.vb N) x) (Ioc 0 (start N)) ∧
    ‖(∫ x : ℝ in Ioc 0 (start N), Mellin.wb ζ (p.vb N) x) -
      up (Mellin.wb ζ (p.vb N)) (start N) height‖ ≤
        3 * wap k d C K * N^5 * Real.exp (-9*N/4) := by
  let L := wap k d C K * N^4 * Real.exp (N/100)
  let F := Mellin.wb ζ (p.vb N)
  have hn := h.xl
  have hv := h.wav K
  have hL : 0 ≤ L := by unfold L; positivity
  have ha (x : ℝ) (hx : x ∈ Ioc 0 (start N)) : vax F (zr N) x := by
    refine hζ.vin hx.1 fun s hs ht => h.zs hs ?_
    have hu := hx.2
    unfold start at hu
    linarith
  have hb (x : ℝ) (hx : x ∈ Ioc 0 (start N)) (s : ℂ) (hs : zb C s) (he : s.re = x) :
      ‖F s‖ ≤ L * Real.exp (ζ.re * s.arg) :=
    h.zgx hk hζ.im hs (he.trans_le hx.2)
  obtain ⟨hi,hu⟩ := xhs hζ.xo hζ.pos.le
    (show 0 ≤ 2*L*Real.exp (-5*N/2) by positivity) ha
    (fun x hx _ ht => hζ.xhd hx.1 ht hL (hb x hx))
    (fun x hx => hζ.vhc hx.1 hL (hb x hx))
  rw [corner,hζ.wcd] at hu
  refine ⟨hi,hu.trans ?_⟩
  calc
    _ = 3 * wap k d C K * N^5 * Real.exp (N/100 + -5*N/2) := by
      rw [Real.exp_add]; unfold L start; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
def zt (C K : ℝ) := 4 * (10:ℝ)^10 * C^4 * Real.exp (zw K)
lemma zcw (C K : ℝ) : 0 ≤ zt C K := by
  unfold zt
  positivity
namespace va
lemma wfz (h : p.va C N) (hs : zb C s) :
    ‖p.wh N s‖ ≤ 4 * (10:ℝ)^10 * C^4 * Real.exp (-s.re/128) := by
  have hu (P : za) (hp : P.wa C) (hsp : P.zh 1) :
      ‖P.B s‖ ≤ 10^10 * C^4 * Real.exp (-s.re/128) * 2 := by
    have h₁ := hp.waj hs zero_le_one hsp
    rw [one_pow,mul_one] at h₁
    refine h₁.trans (mul_le_mul ?_ hp.total_le P.xbn.le (by positivity))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [Complex.re_le_norm s])) (by positivity)
  exact (norm_sub_le (p.base.B s) ((p.right N).B s)).trans
    ((add_le_add (hu _ h.base p.wek) (hu _ h.right h.xgq)).trans_eq (by ring))
lemma zy (h : p.va C N) (hζ : Tilt C K N ζ) (hs : zb C s)
    (ht : start N ≤ s.re) :
    ‖Mellin.wb ζ (p.wh N) s‖ ≤
      zt C K * Real.exp (-1/256*s.re) * Real.exp (ζ.re * s.arg) := by
  have hl := (hζ.xed.trans ht).trans (Complex.re_le_norm s)
  have hu := h.wfz hs
  have hb := zbh (by positivity) hl hs.norm_le hζ.im
    (hu.trans (le_mul_of_one_le_right (by positivity) hl))
  refine hb.trans ?_
  rw [mul_assoc _ (Real.exp (-s.re/128)),← Real.exp_add,
    zt,mul_assoc _ (Real.exp (zw K)),← Real.exp_add,
    mul_assoc _ (Real.exp (zw K + _)),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.pos])) (by positivity)
lemma vbp (h : p.va C N) (hs : zb C s) :
    AnalyticAt ℂ (p.wh N) s := (h.base.vg hs).sub (h.right.vg hs)
lemma zfu (h : p.va C N) (hζ : Tilt C K N ζ) :
    IntegrableOn (fun x : ℝ => Mellin.wb ζ (p.wh N) x) (Ioi (start N)) ∧
    ‖upper (Mellin.wb ζ (p.wh N)) (start N) height‖ ≤
      512 * zt C K * N^5 * Real.exp (-9*N/4) := by
  let F := Mellin.wb ζ (p.wh N)
  have ha (x : ℝ) (hx : start N ≤ x) : vax F (zr N) x :=
    hζ.vin (hζ.xo.trans_le hx) fun _ hs _ => h.vbp hs
  have hb (x : ℝ) (hx : start N ≤ x) (s : ℂ) (hs : zb C s) (he : s.re = x) :
      ‖F s‖ ≤ zt C K * Real.exp (-1/256*x) * Real.exp (ζ.re * s.arg) := by
    subst x
    exact h.zy hζ hs hx
  have hn := h.xl
  have hv := zcw C K
  have hd (x : ℝ) (hx : start N ≤ x) :
      ‖bent F (zr N) x‖ ≤ 2 * zt C K * Real.exp (-5*N/2) *
        Real.exp (-1/256*x) := by
    refine (hζ.vhc (hζ.xo.trans_le hx)
      (mul_nonneg hv (Real.exp_pos _).le) (hb x hx)).trans_eq ?_
    ring
  obtain ⟨hi,hu⟩ := xgx hζ.xo.le hζ.pos.le (by norm_num : (-1:ℝ)/256 < 0)
    hv (by positivity) ha
    (fun x hx _ ht => hζ.xhd (hζ.xo.trans_le hx) ht
      (mul_nonneg hv (Real.exp_pos _).le) (hb x hx)) hd
  rw [hζ.wcd] at hu
  refine ⟨hi,hu.trans ?_⟩
  calc
    _ = 512 * zt C K * Real.exp (-5*N/2) := by ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.N_ge))
      (Real.exp_le_exp.mpr (by linarith [h.xl])) (by positivity) (by positivity)
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Mellin
open Complex (I)
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {G : ℂ → ℂ} {L : ℝ}
structure xh (N : ℝ) (F : ℂ → ℂ) : Prop where
  vert : IntervalIntegrable (fun t => F (line (start N) t)) volume (-height) 0
  ray : IntegrableOn (fun x : ℝ => F x) (Ioi (start N))
lemma xh.add (hF : xh N F) (hG : xh N G) : xh N (F+G) :=
  ⟨hF.vert.add hG.vert, Integrable.add hF.ray hG.ray⟩
lemma xh.const_mul (hF : xh N F) (c : ℂ) :
    xh N (fun s => c * F s) :=
  ⟨hF.vert.const_mul c, Integrable.const_mul hF.ray c⟩
lemma xh.xff (hF : xh N F) (hG : xh N G) :
    upper (F+G) (start N) height = upper F (start N) height + upper G (start N) height := by
  simp only [upper,up,Pi.add_apply,intervalIntegral.integral_add hF.vert hG.vert,
    integral_add hF.ray hG.ray]
  ring
lemma xen (c : ℂ) (F : ℂ → ℂ) (N : ℝ) :
    upper (fun s => c * F s) (start N) height = c * upper F (start N) height := by
  unfold upper up
  erw [intervalIntegral.integral_const_mul,integral_const_mul]
  rw [mul_add c, mul_left_comm c I]
lemma vhj (N : ℝ) (ζ : ℂ) (F : ℂ → ℂ) :
    upper (wb ζ F) (start N) height = tail N ζ F := by
  unfold upper up tail
  erw [intervalIntegral.integral_const_mul]
  rfl
lemma xh.viv (hF : xh N F) (ht : 0 ≤ start N)
    (hi : IntegrableOn (fun x : ℝ => F x) (Ioc 0 (start N))) :
    (∫ x : ℝ in Ioi 0, F x) = (∫ x : ℝ in Ioc 0 (start N), F x) -
        up F (start N) height + upper F (start N) height := by
  rw [← Ioc_union_Ioi_eq_Ioi ht,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hF.ray,upper]
  ring
lemma Tilt.vertical (h : Tilt C K N ζ)
    (hF : ∀ s : ℂ, zb C s → s.re = start N → AnalyticAt ℂ F s) :
    IntervalIntegrable (fun t => wb ζ F (line (start N) t)) volume (-height) 0 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (neg_nonpos.mpr height_pos.le)]
  intro t ht
  rw [← h.wcd] at ht
  have hs := h.wdk h.xo ht
  exact ((xaw ζ hs.pos (hF _ hs (wd _ _))).continuousAt.comp
    (vbd _ _).continuousAt).continuousWithinAt
lemma xh.zcj (hN : 10000 ≤ N) (ζ : ℂ) :
    xh N (wb ζ (ve N)) :=
  ⟨vcw hN ζ,zey hN ζ⟩
lemma xev (hT : 0 ≤ start N) (hL : 0 ≤ L)
    (hv : IntervalIntegrable (fun t => F (line (start N) t)) volume (-height) 0)
    (hm : AEStronglyMeasurable (fun x : ℝ => F x) (volume.restrict (Ioi (start N))))
    (hb : ∀ t ∈ Icc (-height) 0, ‖F (line (start N) t)‖ ≤ L)
    (hd : ∀ x : ℝ, start N < x → ‖F x‖ ≤ L * Real.exp (-1/100*x)) :
    xh N F ∧ ‖upper F (start N) height‖ ≤ 120*L := by
  have hc : (-1:ℝ)/100 < 0 := by norm_num
  have hi := Integrable.const_mul (integrableOn_exp_mul_Ioi hc (start N)) L
  have he := (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
    (fun x hx => hd x hx)
  refine ⟨⟨hv,hi.mono' hm he⟩, (norm_add_le _ _).trans
    ((add_le_add (veu height_pos.le hb) (norm_integral_le_of_norm_le hi he)).trans ?_)⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hc]
  have hp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le hT)
  linarith [mul_le_mul_of_nonneg_left height_le hL,mul_le_mul_of_nonneg_left hp hL]
end Mellin
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
variable (p)
def xah (C K : ℝ) :=
  (p.vu 1 + p.vu (4*C+1)) * (2*p.base.w 1) * Real.exp (zw K)
def residual (N : ℝ) (ζ : ℂ) := Mellin.wb ζ (p.wj N - p.vi N)
def wv (N : ℝ) : ℂ := (tiny p.base N : ℂ) / (√(2*π) : ℝ)
lemma xdz (N : ℝ) (ζ : ℂ) :
    Mellin.wb ζ (p.vi N) =
      fun s => p.wv N * Mellin.wb ζ (ve N) s := by
  ext1 s
  unfold Mellin.wb wv vi
  ring
lemma xcg (N : ℝ) (ζ : ℂ) :
    p.residual N ζ =
      Mellin.wb ζ (p.wj N) - Mellin.wb ζ (p.vi N) := by
  ext1 s
  simp only [residual, Mellin.wb, Pi.sub_apply,mul_sub]
lemma vbh (hC : 0 ≤ C) (K : ℝ) : 0 ≤ p.xah C K := by
  have hw := p.base.pos 1 p.pos
  have hm := p.xy zero_le_one
  have hn := p.xy (show 0 ≤ 4*C+1 by positivity)
  unfold xah
  positivity
variable {p}
namespace va
lemma zcm (h : p.va C N) (hζ : Tilt C K N ζ)
    (hs : zb C s) (ht : start N ≤ s.re) (ha : ζ.re * s.arg ≤ 0)
    (hb : ‖p.wj N s - p.vi N s‖ ≤
      (p.vu 1 + p.vu (4*C+1)) * tiny p.base N * ‖s‖ * Real.exp (-s.re)) :
    ‖p.residual N ζ s‖ ≤
      p.xah C K * Real.exp (-9*N/4) * Real.exp (-1/100*s.re) := by
  have hn := h.xl
  have hc := h.vr
  have hq := p.xd N
  have hw := p.base.pos 1 p.pos
  have hm := p.xy zero_le_one
  have hk := p.xy (show 0 ≤ 4*C+1 by positivity)
  rw [mul_right_comm _ ‖s‖] at hb
  have hu := zbh (F:=p.wj N - p.vi N)
    (by positivity) ((hζ.xed.trans ht).trans (Complex.re_le_norm s)) hs.norm_le hζ.im hb
  refine hu.trans ?_
  calc
    _ = p.xah C K * Real.exp (-N-s.re+s.re/1000+ζ.re*s.arg) := by
      simp only [xah,tiny,sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (p.xah C K),← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (p.vbh hc.le K)
      unfold start at ht
      linarith
lemma vft (h : p.va C N) (hζ : Tilt C K N ζ)
    (ht : t ∈ Icc (-height) 0) :
    ‖p.residual N ζ (line (start N) t)‖ ≤ p.xah C K * Real.exp (-9*N/4) := by
  have hline := hζ.wdk hζ.xo (t:=t) (by rw [hζ.wcd]; exact ht)
  have hx : (line (start N) t).re < 7*N/4 := by
    rw [wd,start]
    linarith [h.xl]
  have hr := (wd (start N) t).ge
  have hs := h.zcm hζ hline hr (hζ.zfj hζ.xo ht.2)
  refine (hs ?_).trans (mul_le_of_le_one_right
    (mul_nonneg (p.vbh h.vr.le K) (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (by linarith [hline.pos])))
  have hq := p.xd N
  refine (p.wha h.base h.small hline hx).trans ?_
  gcongr
  exact le_add_of_nonneg_left (p.xy zero_le_one)
lemma zgf (h : p.va C N) (hζ : Tilt C K N ζ) (hx : start N < x) :
    ‖p.residual N ζ x‖ ≤ p.xah C K * Real.exp (-9*N/4) * Real.exp (-1/100*x) := by
  have hx' := hζ.xo.trans hx
  refine h.zcm hζ (zb.ofReal h.level hx') hx.le ?_ ?_
  · rw [Complex.arg_ofReal_of_nonneg hx'.le, mul_zero]
  · rw [Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hx'.le]
    have hq := p.xd N
    refine (p.vbw N hx').trans ?_
    gcongr
    exact le_add_of_nonneg_right (p.xy (by linarith [h.vr]))
lemma vfr (h : p.va C N) (hζ : Tilt C K N ζ) :
    xh N (p.residual N ζ) ∧ ‖upper (p.residual N ζ) (start N) height‖ ≤
      120 * p.xah C K * N^5 * Real.exp (-9*N/4) := by
  have hm : xh N (Mellin.wb ζ (p.vi N)) := by
    rw [p.xdz]
    exact (xh.zcj hζ.level ζ).const_mul _
  have hv := hζ.vertical (F:=p.wj N) fun s hs he =>
    p.vbg h.base h.small hs (by rw [he,start]; linarith [h.xl])
  have hh : ContinuousOn (fun x : ℝ => Mellin.wb ζ (p.wj N) x)
      (Ioi (start N)) := by
    intro x hx
    have hx' := hζ.xo.trans hx
    have ha : AnalyticAt ℂ (p.wj N) x := by
      have hl := h.left.vg (zb.ofReal (by linarith [h.vr,h.xc,h.level]) hx')
      rw [h.zbi] at hl
      exact hl.sub (h.base.vg (zb.ofReal h.level hx'))
    exact ((xaw ζ hx' ha).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hL := p.vbh h.vr.le K
  have h₁ := hv.sub hm.vert
  have h₂ := (hh.aestronglyMeasurable measurableSet_Ioi).sub
    (Integrable.aestronglyMeasurable hm.ray)
  obtain ⟨hi,hu⟩ := xev (F:=p.residual N ζ) (L:=p.xah C K * Real.exp (-9*N/4))
    hζ.xo.le (by positivity) (by rw [p.xcg]; exact h₁)
    (by rw [p.xcg]; exact h₂) (fun _ ht => h.vft hζ ht)
    (fun _ hx => h.zgf hζ hx)
  rw [← mul_assoc] at hu
  exact ⟨hi, hu.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.N_ge)) (by positivity))⟩
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
variable (p)
def wcp (C K : ℝ) :=
  3*wap k d C K + 512*zt C K + 120*p.xah C K
lemma zgt (N : ℝ) (ζ : ℂ) :
    upper (Mellin.wb ζ (p.vi N)) (start N) height =
      p.wv N * Mellin.tail N ζ (ve N) := by
  rw [p.xdz,xen,vhj]
lemma xfb (hN : 10000 ≤ N) (ζ : ℂ) :
    xh N (Mellin.wb ζ (p.vi N)) := by
  rw [p.xdz]
  exact (xh.zcj hN ζ).const_mul _
variable {p}
namespace va
lemma partition (h : p.va C N) (ζ : ℂ) :
    Mellin.wb ζ (p.vb N) =
      Mellin.wb ζ (p.wh N) + p.residual N ζ +
        Mellin.wb ζ (p.vi N) := by
  rw [p.xcg]
  ext1 s
  simp only [Pi.add_apply,Pi.sub_apply,Mellin.wb,h.split]
  ring
theorem xfz (h : p.va C N) (hk : 2*(K+2) < (k:ℝ)) (hζ : Tilt C K N ζ) :
    ‖p.score N ζ - p.wv N * Mellin.tail N ζ (ve N)‖ ≤
      p.wcp C K * N^5 * Real.exp (-9*N/4) := by
  obtain ⟨hs,hs'⟩ := h.segment hk hζ
  obtain ⟨ho,ho'⟩ := h.zfu hζ
  obtain ⟨hr,hr'⟩ := h.vfr hζ
  have hj : xh N (Mellin.wb ζ (p.wh N)) :=
    ⟨hζ.vertical fun _ ht _ => h.vbp ht, ho⟩
  have hm := p.xfb hζ.level ζ
  have hf : xh N (Mellin.wb ζ (p.vb N)) := by
    rw [h.partition]
    exact (hj.add hr).add hm
  have he : upper (Mellin.wb ζ (p.vb N)) (start N) height =
      upper (Mellin.wb ζ (p.wh N)) (start N) height +
        upper (p.residual N ζ) (start N) height + p.wv N * Mellin.tail N ζ (ve N) := by
    rw [h.partition,(hj.add hr).xff hm,hj.xff hr,p.zgt]
  rw [p.wdg, hf.viv hζ.xo.le hs, he, ← add_assoc, add_sub_cancel_right]
  refine (norm_add_le _ _).trans ((add_le_add hs'
    ((norm_add_le _ _).trans (add_le_add ho' hr'))).trans_eq ?_)
  unfold wcp
  ring
end va
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {B N A b : ℝ} {ζ : ℂ}
def point (A : ℝ) := line (2*A) (-(2*π))
def vq (N : ℝ) (ζ : ℂ) (z : ℝ) := num ζ z (point (level N z))
lemma zdy (A : ℝ) : point A = 2 * ((A:ℂ) - π*I) := by
  unfold point line
  push_cast
  ring
lemma vff (A : ℝ) : Complex.exp (point A / 2 - A) = -1 := by
  rw [zdy,show (2*((A:ℂ)-π*I))/2 - A = -(π*I) by ring,
    Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num
lemma xie (A : ℝ) : den A (point A) = 0 := by rw [den,vff,add_neg_cancel]
lemma zdr (A : ℝ) : deriv (den A) (point A) = -1/2 := by
  have hd := (((((hasDerivAt_id' (point A)).div_const 2).sub_const (A:ℂ)).cexp).const_add 1)
  rw [vff] at hd
  exact (hd.congr_deriv (by ring)).deriv
lemma zgg {s : ℂ} (hs : s.im ∈ Icc (-height) 0) (hn : den A s = 0) :
    s = point A := by
  have he : Complex.exp (s/2 - A + π*I) = 1 := by
    unfold den at hn
    rw [Complex.exp_add,Complex.exp_pi_mul_I]
    linear_combination -hn
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
  have hi := congrArg Complex.im hk
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  have hk₀ : k = 0 := by
    have hl : -(5*π) ≤ s.im := hs.1
    rcases lt_trichotomy k 0 with hl'|he'|hr'
    · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le,Real.pi_pos]
    · exact he'
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le,Real.pi_pos,hs.2]
  rw [hk₀,Int.cast_zero,zero_mul] at hk
  rw [zdy]
  linear_combination 2 * hk
lemma wil {s : ℂ} (hs : 0 < s.re) (ζ : ℂ) (z : ℝ) :
    DifferentiableAt ℂ (num ζ z) s := by
  have hn : s ≠ 0 := by intro he; simp [he] at hs
  have h₁ : DifferentiableAt ℂ (fun t => t ^ expo ζ) s :=
    ((hasDerivAt_id' s).differentiableAt).cpow_const (Complex.mem_slitPlane_iff.mpr (.inl hs))
  exact (h₁.mul ((differentiableAt_const _).div
    (((hasDerivAt_id' s).differentiableAt).const_mul _) (mul_ne_zero (by norm_num) hn)).cexp).mul_const _
lemma zhb (hN : 10000 ≤ N) (ζ : ℂ) (z : ℝ) (hb : 2 * level N z < b) :
    loop (kernel N ζ z) (start N) b height = 4 * π * I * vq N ζ z := by
  have ha : start N < (point (level N z)).re := by
    rw [point,wd,start]
    linarith [wbs N z]
  have hb' : (point (level N z)).re < b := by rw [point,wd]; exact hb
  have hl : -height < (point (level N z)).im := by
    rw [height,point,vd]; linarith [Real.pi_pos]
  have hu : (point (level N z)).im < 0 := by rw [point,vd]; linarith [Real.pi_pos]
  have hF : DifferentiableOn ℂ (num ζ z) (rect (start N) b height) :=
    fun s hs => (wil (lt_of_lt_of_le (by linarith [xq hN] : 0 < start N)
      hs.1.1) ζ z).differentiableWithinAt
  have hG : DifferentiableOn ℂ (den (level N z)) (rect (start N) b height) := by
    unfold den; fun_prop
  have he := wdi ha hb' hl hu hF hG (xie _)
    (by rw [zdr]; norm_num)
    (fun s hs hne hz => hne (zgg hs.2 hz))
  unfold kernel vq
  rw [he,zdr]
  ring
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {B N : ℝ} {ζ : ℂ}
lemma zev (hN : 10000 ≤ N) (ζ : ℂ) (z : ℝ) :
    IntegrableOn (fun x : ℝ => kernel N ζ z x) (Ioi (start N)) := by
  have ha : 0 < start N := by linarith [xq hN]
  refine (vbr (C:=Real.exp (zad N ζ) * Real.exp (-(1/100)*|z|))
    ha.le (by norm_num : -(1/100:ℝ) < 0) (by positivity) ?_ ?_).1
  · exact fun x hx => (wcg Complex.continuous_ofReal.continuousAt
      (continuousAt_const (y:=z)) (by rw [Complex.ofReal_re]; exact ha.trans hx)
      (wdu _ _) ζ).continuousWithinAt
  · intro x hx
    exact (ven hN hx ζ z).trans_eq (by ring)
lemma wc.wfx (h : wc B N ζ) (z : ℝ) :
    IntegrableOn (fun x : ℝ => kernel N ζ z (line x (-height))) (Ioi (start N)) ∧
    ‖zay (kernel N ζ z) (start N) height‖ ≤
      1000 * Real.exp (zw B - (106/100)*N) * Real.exp (-(1/1000)*|z|) := by
  have ha : 0 < start N := by linarith [xq h.xc]
  have hc : ContinuousOn (fun x => kernel N ζ z (line x (-height))) (Ioi (start N)) := by
    intro x hx
    exact (wcg (s:=fun x => line x (-height)) (by unfold line; fun_prop)
      (continuousAt_const (y:=z)) (by rw [wd]; exact ha.trans hx)
      (zft _ _) ζ).continuousWithinAt
  have hi := vbr (C:=Real.exp (zw B - (106/100)*N) * Real.exp (-(1/1000)*|z|))
    ha.le (by norm_num : -(1/1000:ℝ) < 0) (by positivity) hc
    (fun x hx => (h.zfz hx z).trans_eq (by ring))
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩
lemma wc.zgm (h : wc B N ζ) (z : ℝ) :
    ‖upper (kernel N ζ z) (start N) height - 4 * π * I * vq N ζ z‖ ≤
      1000 * Real.exp (zw B - (106/100)*N) * Real.exp (-(1/1000)*|z|) := by
  have hc : Tendsto (fun x => up (kernel N ζ z) x height) atTop (𝓝 0) := by
    apply vcs (C:=2 * Real.exp (zad (level N z) ζ)) height_pos.le
      (by norm_num : -(1/4:ℝ) < 0)
    filter_upwards [eventually_ge_atTop 10000,eventually_ge_atTop (2*(level N z+1))]
      with x hx hx' t ht
    exact xap hx ht ζ N z hx'
  have hl : ∀ᶠ b : ℝ in atTop, loop (kernel N ζ z) (start N) b height =
      4 * π * I * vq N ζ z :=
    (eventually_gt_atTop _).mono fun b hb => zhb h.xc ζ z hb
  obtain ⟨hi,hb⟩ := h.wfx z
  rw [shift (zev h.xc ζ z) hi hc hl,add_sub_cancel_right]
  exact hb
def xcz (B : ℝ) := 1000 * Real.exp (zw B) * ∫ z : ℝ, Real.exp (-(1/1000)*|z|)
theorem wc.vhn (h : wc B N ζ) (hi : Integrable (vq N ζ)) :
    ‖tail N ζ (ve N) - 4 * π * I * ∫ z, vq N ζ z‖ ≤
      xcz B * Real.exp (-(106/100)*N) := by
  obtain ⟨hu,he⟩ := zgz h.xc ζ
  rw [he]
  erw [← integral_const_mul,← integral_sub hu (hi.const_mul _)]
  have hm := (xbm (by norm_num : -(1/1000:ℝ) < 0)).const_mul
    (1000 * Real.exp (zw B - (106/100)*N))
  refine (norm_integral_le_of_norm_le hm (ae_of_all _ fun z => h.zgm z)).trans_eq ?_
  rw [integral_const_mul,sub_eq_add_neg,Real.exp_add,xcz]
  ring_nf
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
def step (z : ℂ) := (1 + Complex.exp (-2*z))/2
def L (z : ℂ) := z + Complex.log (step z)
def pole (N : ℝ) (z : ℂ) := 2 * ((N:ℂ) + L z - π*I)
def res (N : ℝ) (ζ z : ℂ) :=
  pole N z ^ expo ζ * Complex.exp (-z^2 / (2*pole N z)) * (Complex.tanh z)^2
def span := 2*π
def direction := 1-I
def diag (r : ℝ) := (r:ℂ)*direction
lemma zl : 0 < span := by unfold span; positivity
lemma xeh : 6 ≤ span := by unfold span; linarith [Real.pi_gt_three]
lemma ved : span ≤ 7 := by unfold span; linarith [Real.pi_lt_d2]
lemma vcb (r : ℝ) : diag r = line r (-r) := by
  unfold diag direction line
  push_cast
  ring
@[simp] lemma wdj (r : ℝ) : (diag r).re = r := by rw [vcb,wd]
@[simp] lemma zfb (r : ℝ) : (diag r).im = -r := by rw [vcb,vd]
@[simp] lemma diag_zero : diag 0 = 0 := by simp [diag]
variable {z : ℂ} {r N : ℝ}
lemma wiq (h : 0 < (step z).re) : step z ≠ 0 := by
  intro he
  simp [he] at h
lemma xfd (r : ℝ) : step r = (((1+Real.exp (-2*r))/2 : ℝ) : ℂ) := by
  unfold step
  push_cast
  rfl
lemma wbo (r : ℝ) : 0 < (step r).re := by
  rw [xfd,Complex.ofReal_re]
  positivity
lemma step_pos (h : 0 < z.re) : 0 < (step z).re := by
  have hb : ‖Complex.exp (-2*z)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff]
    norm_num [Complex.mul_re]
    linarith
  rw [step,Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (Complex.exp (-2*z)).re,
    Complex.abs_re_le_norm (Complex.exp (-2*z))]
lemma xdp (z : ℂ) : Complex.cosh z = Complex.exp z * step z := by
  rw [Complex.cosh, step,← mul_div_assoc,mul_add,mul_one,← Complex.exp_add,
    show z + -2*z = -z by ring]
lemma xee (h : 0 < (step z).re) : Complex.exp (L z) = Complex.cosh z := by
  rw [L,Complex.exp_add,Complex.exp_log (wiq h),xdp]
lemma zhc (h : 0 < (step z).re) : Complex.cosh z ≠ 0 := by
  rw [← xee h]
  exact Complex.exp_ne_zero _
lemma zga (r : ℝ) : L r = (Real.log (Real.cosh r) : ℂ) := by
  have hi : (L r).im = 0 := by
    rw [L,xfd,← Complex.ofReal_log (by positivity)]
    simp
  rw [Complex.ofReal_log (Real.cosh_pos r).le,Complex.ofReal_cosh,
    ← xee (wbo r),Complex.log_exp (by rw [hi]; linarith [Real.pi_pos])
      (by rw [hi]; exact Real.pi_pos.le)]
@[simp] lemma zbn : L 0 = 0 := by simpa using zga 0
lemma xij (r : ℝ) : L (line r (-span)) = L r - span*I := by
  have he : step (line r (-span)) = step r := by
    unfold step line span
    push_cast
    rw [show -2*((r:ℂ) + -(2*π)*I) = -2*r + (2*π*I + 2*π*I) by ring,
      Complex.exp_add,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul,mul_one]
  rw [L,L,he,line,Complex.ofReal_neg]
  ring
lemma wfe (N r : ℝ) : pole N r = point (level N r) := by
  rw [pole,zga,level,zdy,Complex.ofReal_add]
lemma vgg (N : ℝ) (ζ : ℂ) (r : ℝ) : res N ζ r = vq N ζ r := by
  rw [res,wfe,vq,num,Complex.ofReal_tanh]
lemma xdq (N : ℝ) (ζ : ℂ) (r : ℝ) : vq N ζ (-r) = vq N ζ r := by
  simp only [vq,num,level,Real.cosh_neg,Real.tanh_neg,Complex.ofReal_neg,neg_sq]
lemma zhm (hr : 0 < r) : (L (diag r)).im < 0 := by
  have hs := step_pos (z:=diag r) (by rwa [wdj])
  have harg := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hs))).2
  have hi : (L (diag r)).im = -r + (step (diag r)).arg := by
    rw [L,Complex.add_im,zfb,Complex.log_im]
  by_contra! hn
  have hr' : r < π := by linarith [Real.pi_pos]
  have hp : 0 ≤ (Complex.exp (L (diag r))).im := by
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith))
  rw [xee hs,vcb,line,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh,← Complex.ofReal_cos,← Complex.ofReal_sin] at hp
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Real.sin_neg,mul_zero,zero_mul,mul_one,zero_add,add_zero] at hp
  have := mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sin_pos_of_pos_of_lt_pi hr hr')
  linarith
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {z : ℂ} {r N : ℝ}
def good := {z : ℂ | 0 < (step z).re}
lemma xw : IsOpen good := by
  unfold good
  exact isOpen_lt continuous_const (by unfold step; fun_prop)
lemma xaj : (0:ℂ) ∈ good := by
  simpa [good] using wbo 0
lemma vdd (hr : 0 ≤ r) : diag r ∈ good := by
  rcases hr.eq_or_lt with he|hp
  · rw [← he,diag_zero]; exact xaj
  · exact step_pos (by rwa [wdj])
lemma vdf (hz : z ∈ good) : DifferentiableAt ℂ L z := by
  have hs : DifferentiableAt ℂ step z := by unfold step; fun_prop
  exact (hasDerivAt_id' z).differentiableAt.add
    (hs.clog (Complex.mem_slitPlane_iff.mpr (.inl hz)))
lemma vhe (hz : z ∈ good) : deriv L z = Complex.tanh z := by
  have he : Complex.cosh =ᶠ[𝓝 z] (fun x => Complex.exp (L x)) :=
    (xw.eventually_mem hz).mono fun _ hx => (xee hx).symm
  have hd := ((vdf hz).hasDerivAt.cexp.congr_of_eventuallyEq he).unique
    (Complex.hasDerivAt_cosh z)
  rw [xee hz] at hd
  rw [Complex.tanh_eq_sinh_div_cosh,eq_div_iff (zhc hz),mul_comm]
  exact hd
lemma wff (hz : z ∈ good) : DifferentiableAt ℂ Complex.tanh z := by
  rw [show Complex.tanh = fun z => Complex.sinh z / Complex.cosh z from
    funext Complex.tanh_eq_sinh_div_cosh]
  exact (Complex.hasDerivAt_sinh z).differentiableAt.div
    (Complex.hasDerivAt_cosh z).differentiableAt (zhc hz)
lemma xca : deriv Complex.tanh 0 = 1 := by
  rw [show Complex.tanh = fun z => Complex.sinh z / Complex.cosh z from
    funext Complex.tanh_eq_sinh_div_cosh]
  erw [((Complex.hasDerivAt_sinh 0).div (Complex.hasDerivAt_cosh 0) (by simp)).deriv]
  simp
lemma xck (N : ℝ) (z : ℂ) : (pole N z).re = 2 * (N + (L z).re) := by
  norm_num [pole,Complex.mul_re]
lemma xdk (N : ℝ) (z : ℂ) : (pole N z).im = 2 * ((L z).im - π) := by
  norm_num [pole,Complex.mul_im]
lemma zdx (hz : z ∈ good) (hp : 0 < (pole N z).re) (ζ : ℂ) :
    DifferentiableAt ℂ (res N ζ) z := by
  have hn : pole N z ≠ 0 := by intro he; simp [he] at hp
  have h₁ : DifferentiableAt ℂ (pole N) z :=
    (((vdf hz).const_add (N:ℂ)).sub_const (π*I)).const_mul _
  have h₂ := h₁.cpow_const (c:=expo ζ) (Complex.mem_slitPlane_iff.mpr (.inl hp))
  have h₃ := ((((hasDerivAt_id' z).differentiableAt.pow 2).neg).div
    (h₁.const_mul 2) (mul_ne_zero (by norm_num) hn)).cexp
  exact (h₂.mul h₃).mul ((wff hz).pow 2)
lemma vad (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
lemma vdt : DifferentiableOn ℂ (dslope L 0) good := by
  rw [Complex.differentiableOn_dslope (xw.mem_nhds xaj)]
  exact fun _ hz => (vdf hz).differentiableWithinAt
lemma wgj : deriv (dslope L 0) 0 = 1/2 := by
  let H := dslope L 0
  have hd : DifferentiableOn ℂ H good := vdt
  have he : Complex.tanh =ᶠ[𝓝 0] (fun z => H z + z * deriv H z) := by
    filter_upwards [xw.eventually_mem xaj] with z hz
    have h : L = fun z => z * H z := funext fun z => by
      simp only [H,vad,zbn,sub_zero]
    rw [← vhe hz,h]
    erw [((hasDerivAt_id' z).mul
      (hd.differentiableAt (xw.mem_nhds hz)).hasDerivAt).deriv,one_mul]
  have h₁ := (hd.differentiableAt (xw.mem_nhds xaj)).hasDerivAt
  have h₂ := ((hd.deriv xw).differentiableAt (xw.mem_nhds xaj)).hasDerivAt
  have h := (h₁.add ((hasDerivAt_id' 0).mul h₂)).congr_of_eventuallyEq he
  have h' := h.deriv
  rw [xca,zero_mul,add_zero,one_mul] at h'
  change deriv H 0 = _
  linear_combination -h'/2
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
structure Far (N : ℝ) (z : ℂ) : Prop where
  xc : 10000 ≤ N
  loc : span ≤ z.re
  depth : z.im ∈ Icc (-span) 0
variable {z : ℂ} {r N : ℝ}
namespace Far
lemma pos (h : Far N z) : 0 < z.re := zl.trans_le h.loc
lemma good (h : Far N z) : z ∈ Mellin.good := step_pos h.pos
lemma xfe (h : Far N z) : ‖Complex.exp (-2*z)‖ ≤ 1/2 := by
  rw [Complex.norm_exp]
  norm_num [Complex.mul_re]
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*z.re),
    h.loc,xeh])
lemma vfc (h : Far N z) : 1/4 ≤ ‖step z‖ ∧ ‖step z‖ ≤ 1 := by
  rw [step,norm_div]
  have hu := norm_add_le (1:ℂ) (Complex.exp (-2*z))
  have hl := norm_sub_norm_le (1:ℂ) (-Complex.exp (-2*z))
  rw [sub_neg_eq_add,norm_neg,norm_one] at hl
  rw [norm_one] at hu
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  constructor <;> linarith [h.xfe]
lemma whs (h : Far N z) : ‖Complex.tanh z‖ ≤ 4 := by
  have hs : Complex.sinh z = Complex.exp z * ((1-Complex.exp (-2*z))/2) := by
    rw [Complex.sinh,← mul_div_assoc,mul_sub,mul_one,← Complex.exp_add,
      show z + -2*z = -z by ring]
  rw [Complex.tanh_eq_sinh_div_cosh,hs,xdp,mul_div_mul_left _ _
    (Complex.exp_ne_zero _),norm_div,norm_div]
  have hl := h.vfc.1
  have hu := norm_sub_le (1:ℂ) (Complex.exp (-2*z))
  rw [div_le_iff₀ (by linarith : 0 < ‖step z‖)]
  rw [norm_one] at hu
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [h.xfe]
lemma L_re (h : Far N z) : z.re - 2 ≤ (L z).re ∧ (L z).re ≤ z.re := by
  rw [L,Complex.add_re,Complex.log_re]
  have hs := h.vfc
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) hs.1
  rw [show (1/4:ℝ) = (2^2:ℝ)⁻¹ by norm_num,Real.log_inv,Real.log_pow] at hl
  norm_num at hl
  constructor
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · linarith [Real.log_nonpos (norm_nonneg _) hs.2]
lemma L_im (h : Far N z) : -(5*π/2) ≤ (L z).im ∧ (L z).im ≤ π/2 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (.inl (show 0 < (step z).re from h.good)))
  rw [L,Complex.add_im,Complex.log_im]
  have hl : -(2*π) ≤ z.im := h.depth.1
  constructor <;> linarith [h.depth.2]
lemma xbu (h : Far N z) :
    199/100 * (N+z.re) ≤ (pole N z).re ∧ (pole N z).re ≤ 2 * (N+z.re) := by
  rw [xck]
  constructor <;> linarith [h.L_re.1,h.L_re.2,h.xc,h.pos]
lemma wea (h : Far N z) : 0 < (pole N z).re := by
  linarith [h.xbu.1,h.xc,h.pos]
lemma xbv (h : Far N z) : -32 ≤ (pole N z).im ∧ (pole N z).im ≤ -π := by
  rw [xdk]
  constructor <;> linarith [h.L_im.1,h.L_im.2,Real.pi_lt_four]
lemma zat (h : Far N z) : 1 ≤ ‖pole N z‖ ∧ ‖pole N z‖ ≤ 201/100 * (N+z.re) := by
  constructor
  · exact le_trans (by linarith [h.xbu.1,h.xc,h.pos]) (Complex.re_le_norm _)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos h.wea,abs_of_neg (by linarith [h.xbv.2,Real.pi_pos])]
    linarith [h.xbu.2,h.xbv.1,h.xc,h.pos]
lemma diff (h : Far N z) (ζ : ℂ) : DifferentiableAt ℂ (res N ζ) z :=
  zdx h.good h.wea ζ
end Far
lemma vex (N r : ℝ) : (pole N (line r (-span))).im = -(6*π) := by
  rw [xdk,xij,zga,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_im,Complex.I_re,span]
  ring
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {z : ℂ} {N B d : ℝ} {ζ : ℂ}
lemma zgw (z p : ℂ) :
    (z^2 / (2*p)).re =
      ((z.re^2 - z.im^2) * p.re + 2*z.re*z.im*p.im) / (2*‖p‖^2) := by
  rw [show z^2 / (2*p) = z^2/p/2 by ring]
  rw [Complex.div_ofNat_re,Complex.div_re,Complex.normSq_eq_norm_sq,
    sq z,Complex.mul_re,Complex.mul_im]
  ring
private lemma whu {r s x w : ℝ} (hs : 0 < s) (hx : 199/100*s ≤ x)
    (hw : 0 < w) (hu : w ≤ 201/100*s) :
    24/100*r^2/s ≤ r^2*x/(2*w^2) := by
  have h₁ : 24/100 * (2*w^2) ≤ x*s := by
    have h₂ : w^2 ≤ (201/100*s)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hx hs.le,sq_nonneg s]
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r)]
lemma Far.gaussian (h : Far N z) :
    24/100*z.re^2/(N+z.re) - 1 ≤ (z^2 / (2*pole N z)).re := by
  have hs : 0 < N+z.re := by linarith [h.xc,h.pos]
  have hw := one_pos.trans_le h.zat.1
  have hv := whu (r:=z.re) hs h.xbu.1 hw h.zat.2
  have hl : 10000 ≤ (pole N z).re := by linarith [h.xbu.1,h.xc,h.loc,xeh]
  have hp := Complex.re_le_norm (pole N z)
  have ht : z.im^2 ≤ 49 := by nlinarith [h.depth.1,h.depth.2,ved]
  have hb : z.im^2*(pole N z).re ≤ 2*‖pole N z‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht h.wea.le]
  have hy : 0 ≤ 2*z.re*z.im*(pole N z).im := mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by have := h.pos; positivity) h.depth.2)
    (by linarith [h.xbv.2,Real.pi_pos])
  rw [zgw]
  refine (sub_le_sub hv (le_refl 1)).trans ?_
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
  linarith
lemma wc.vhx (h : wc B N ζ) (hf : Far N z)
    (hd : 0 ≤ d) (hi : (pole N z).im ≤ -(d*π)) :
    ζ.re * (pole N z).arg ≤ -(49/100*d*N^2/(N+z.re)) := by
  have hs : 0 < N+z.re := by linarith [hf.xc,hf.pos]
  have hw := one_pos.trans_le hf.zat.1
  have him : (pole N z).im < 0 := by linarith [hf.xbv.2,Real.pi_pos]
  refine (h.angle him).trans ?_
  rw [← neg_div,div_le_div_iff₀ hw hs]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.omega.le) hs.le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.freq hd) hs.le
  have h₃ := mul_le_mul_of_nonneg_left hf.zat.2 (show 0 ≤ d*N^2 by positivity)
  nlinarith only [h₁,h₂,h₃,mul_nonneg (show 0 ≤ d*N^2 by positivity) hs.le]
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {z : ℂ} {N B d r : ℝ} {ζ : ℂ}
lemma wc.xgd (h : wc B N ζ) (hf : Far N z)
    (hd : 0 ≤ d) (hi : (pole N z).im ≤ -(d*π)) :
    ‖res N ζ z‖ ≤ 16 * Real.exp (zw B + 1 + (N+z.re)/1000 -
      (49/100*d*N^2 + 24/100*z.re^2)/(N+z.re)) := by
  have hp := xcr (x:=N+z.re) h.band hf.zat.1
    (hf.zat.2.trans (by linarith [hf.xc,hf.pos]))
  rw [res,norm_mul,norm_mul,norm_pow,Complex.norm_exp,neg_div,Complex.neg_re]
  have hs : ‖Complex.tanh z‖ ^ 2 ≤ 16 := by nlinarith [hf.whs,norm_nonneg (Complex.tanh z)]
  rw [mul_comm (16:ℝ)]
  refine mul_le_mul ?_ hs (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,add_div (49/100*d*N^2)]
  linarith [h.vhx hf hd hi,hf.gaussian]
def wao (B : ℝ) := 16 * Real.exp (zw B + 1)
lemma zcg (B : ℝ) : 0 < wao B := by unfold wao; positivity
private lemma zhz (hN : 0 < N) (hr : 0 < r) :
    (N+r)/1000 - (49/100*1*N^2 + 24/100*r^2)/(N+r) ≤ -(1/100)*r := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N-r)]
private lemma xhz (hN : 0 < N) (hr : 0 < r) :
    (N+r)/1000 - (49/100*6*N^2 + 24/100*r^2)/(N+r) ≤ -(11/10)*N + -(1/100)*r := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (3*N-r),mul_pos hN hr]
lemma wc.wfm (h : wc B N ζ) (hf : Far N z) :
    ‖res N ζ z‖ ≤ wao B * Real.exp (-(1/100)*z.re) := by
  refine (h.xgd hf (by norm_num : (0:ℝ) ≤ 1)
    (by rw [one_mul]; exact hf.xbv.2)).trans ?_
  rw [wao,mul_assoc (16:ℝ),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [zhz h.pos hf.pos])
lemma wc.whq (h : wc B N ζ) (hr : span ≤ r) :
    ‖res N ζ (line r (-span))‖ ≤
      wao B * Real.exp (-(11/10)*N) * Real.exp (-(1/100)*r) := by
  have hf : Far N (line r (-span)) :=
    ⟨h.xc,by rwa [wd],by rw [vd]; exact ⟨le_rfl,neg_nonpos.mpr zl.le⟩⟩
  refine (h.xgd hf (by norm_num : (0:ℝ) ≤ 6)
    (vex N r).le).trans ?_
  rw [wd,wao,mul_assoc (16:ℝ),mul_assoc (16:ℝ),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [xhz h.pos (zl.trans_le hr)])
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N B r t : ℝ} {ζ : ℂ}
lemma wc.vdv (h : wc B N ζ) (hr : span ≤ r) (ht : t ∈ Icc (-span) 0) :
    Far N (line r t) := ⟨h.xc,by rwa [wd],by rwa [vd]⟩
lemma wc.wdy (h : wc B N ζ) : Continuous (fun r : ℝ => res N ζ r) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hp : 0 < (pole N r).re := by
    rw [wfe,point,wd]
    linarith [h.pos,wbs N r]
  exact (zdx (wbo r) hp ζ).continuousAt.comp
    Complex.continuous_ofReal.continuousAt
lemma wc.zew (h : wc B N ζ) :
    IntegrableOn (fun r : ℝ => res N ζ r) (Ioi span) := by
  refine (vbr zl.le (by norm_num : -(1/100:ℝ) < 0)
    (zcg B).le h.wdy.continuousOn ?_).1
  intro r hr
  have hf := h.vdv hr ⟨neg_nonpos.mpr zl.le,le_rfl⟩
  simpa only [zk,Complex.ofReal_re] using h.wfm hf
lemma wc.xei (h : wc B N ζ) :
    IntegrableOn (fun r : ℝ => res N ζ (line r (-span))) (Ioi span) ∧
    ‖zay (res N ζ) span span‖ ≤ 100 * wao B * Real.exp (-(11/10)*N) := by
  have hc : ContinuousOn (fun r => res N ζ (line r (-span))) (Ioi span) := by
    intro r hr
    have hf := h.vdv (le_of_lt hr) ⟨le_rfl,neg_nonpos.mpr zl.le⟩
    exact (((hf.diff ζ).continuousAt).comp (f:=fun x => line x (-span))
      (by unfold line; fun_prop)).continuousWithinAt
  have hi := vbr zl.le (by norm_num : -(1/100:ℝ) < 0)
    (mul_nonneg (zcg B).le (Real.exp_nonneg (-(11/10)*N))) hc
    (fun r hr => h.whq hr)
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩
lemma wc.zht (h : wc B N ζ) :
    upper (res N ζ) span span = zay (res N ζ) span span := by
  have hc : Tendsto (fun x => up (res N ζ) x span) atTop (𝓝 0) := by
    apply vcs (C:=wao B) zl.le (by norm_num : -(1/100:ℝ) < 0)
    filter_upwards [eventually_ge_atTop span] with x hx t ht
    exact (h.wfm (h.vdv hx ht)).trans_eq (by rw [wd])
  have hl : ∀ᶠ b in atTop, loop (res N ζ) span b span = 0 := by
    filter_upwards [eventually_ge_atTop span] with b hb
    refine zbb hb zl.le fun z hz => ?_
    exact ((show Far N z from ⟨h.xc,hz.1.1,hz.2⟩).diff ζ).differentiableWithinAt
  simpa only [add_zero] using shift h.zew h.xei.1 hc hl
lemma wc.xem (h : wc B N ζ) : Integrable (vq N ζ) := by
  have hr : IntegrableOn (vq N ζ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zl.le,show vq N ζ = fun r : ℝ => res N ζ r
      from funext fun _ => (vgg _ _ _).symm]
    exact (h.wdy.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h.zew
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a:=0)]
  apply IntegrableOn.union _ hr
  apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
  have hr' : IntegrableOn (vq N ζ) (Ioi (-0)) := by rwa [neg_zero]
  exact hr'.comp_neg_Iio.congr (ae_of_all _ (xdq N ζ))
lemma wc.vgh (h : wc B N ζ) :
    (∫ z, vq N ζ z) =
      2 * ((∫ r in (0:ℝ)..span, res N ζ r) + ∫ r : ℝ in Ioi span, res N ζ r) := by
  rw [← integral_add_compl measurableSet_Iic h.xem,compl_Iic]
  have he : (∫ z in Iic 0, vq N ζ z) = ∫ z in Ioi 0, vq N ζ z := by
    simpa only [neg_zero,xdq] using (integral_comp_neg_Iic 0 (vq N ζ))
  rw [he,← two_mul,← Ioc_union_Ioi_eq_Ioi zl.le,
    show vq N ζ = fun r : ℝ => res N ζ r from funext fun _ => (vgg _ _ _).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h.wdy.integrableOn_Icc.mono_set Ioc_subset_Icc_self) h.zew,
    intervalIntegral.integral_of_le zl.le]
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {z : ℂ} {r t N : ℝ}
def disk := ball (8:ℂ) (801/100)
lemma zfm (z : ℂ) : dist z 8 ^ 2 = (z.re-8)^2 + z.im^2 := by
  rw [dist_eq_norm_sub,Complex.sq_norm,Complex.normSq_apply]
  norm_num
  ring
lemma xhk (hz : z ∈ closedBall (8:ℂ) (801/100)) (hn : z.re ≤ 0) :
    -(1/2) < z.im ∧ z.im < 1/2 := by
  have hs := (sq_le_sq₀ (dist_nonneg) (by norm_num : (0:ℝ) ≤ 801/100)).mpr (mem_closedBall.mp hz)
  rw [zfm] at hs
  constructor <;> nlinarith [sq_nonneg z.re]
lemma zff (hz : z ∈ closedBall (8:ℂ) (801/100)) : z ∈ good := by
  rcases lt_or_ge 0 z.re with hp|hn
  · exact step_pos hp
  have hi := xhk hz hn
  have hc : 0 < Real.cos (-2*z).im := by
    apply Real.cos_pos_of_mem_Ioo
    norm_num [Complex.mul_im]
    constructor <;> linarith [Real.pi_gt_three]
  change 0 < (step z).re
  rw [step,Complex.div_ofNat_re,Complex.add_re,Complex.one_re,Complex.exp_re]
  positivity
lemma xdy (hr : z.re ∈ Icc 0 span) (hi : -z.re ≤ z.im) (hu : z.im ≤ 0) :
    z ∈ disk := by
  apply mem_ball.mpr
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 801/100),zfm]
  have hs : z.im^2 ≤ z.re^2 := by nlinarith [hr.1]
  nlinarith [hr.1,hr.2,ved]
lemma zhe (hr : r ∈ Icc 0 span) : diag r ∈ disk :=
  xdy (by rwa [wdj]) (by rw [wdj,zfb]) (by rw [zfb]; exact neg_nonpos.mpr hr.1)
lemma top_mem (hr : r ∈ Icc 0 span) : (r:ℂ) ∈ disk :=
  xdy (by rwa [Complex.ofReal_re]) (by simp [hr.1]) (by simp)
lemma left_mem (ht : t ∈ Icc (-span) 0) : line span t ∈ disk :=
  xdy (by rw [wd]; exact ⟨zl.le,le_rfl⟩)
    (by rw [wd,vd]; exact ht.1) (by rw [vd]; exact ht.2)
def zbd (N : ℝ) := ∀ z ∈ disk, 0 < (pole N z).re
lemma zcd : ∀ᶠ N in atTop, zbd N := by
  have hc : ContinuousOn L (closedBall (8:ℂ) (801/100)) :=
    fun _ hz => (vdf (zff hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  filter_upwards [eventually_gt_atTop C] with N hN z hz
  rw [xck]
  have h₁ := (Complex.abs_re_le_norm (L z)).trans (hC z (ball_subset_closedBall hz))
  linarith [neg_le_abs (L z).re]
lemma zbd.diff (h : zbd N) (ζ : ℂ) : DifferentiableOn ℂ (res N ζ) disk :=
  fun _ hz => (zdx (zff (ball_subset_closedBall hz)) (h _ hz) ζ).differentiableWithinAt
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N B : ℝ} {ζ : ℂ}
def segment (N : ℝ) (ζ : ℂ) := direction * ∫ r in (0:ℝ)..span, res N ζ (diag r)
lemma vhk (r : ℝ) : HasDerivAt diag direction r := by
  have h := (zai r).mul_const direction; simp only [one_mul] at h; exact h
lemma zbp {F G : ℂ → ℂ} (hF : ContinuousOn F disk)
    (hG : ∀ z ∈ disk, HasDerivAt G (F z) z) {a b : ℝ} (hab : a ≤ b)
    {c : ℂ} {γ : ℝ → ℂ} (hγ : ∀ r, HasDerivAt γ c r) (hm : MapsTo γ (Icc a b) disk) :
    c * (∫ r in a..b, F (γ r)) = G (γ b) - G (γ a) := by
  erw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G ∘ γ) ?_ ?_
  · rw [uIcc_of_le hab]
    intro r hr
    exact ((hG _ (hm hr)).comp r (hγ r)).congr_deriv (mul_comm _ _)
  · apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hF.comp (fun r _ => (hγ r).continuousAt.continuousWithinAt) hm
lemma zbd.xhh (h : zbd N) (ζ : ℂ) :
    segment N ζ = (∫ r in (0:ℝ)..span, res N ζ r) - up (res N ζ) span span := by
  have hf := h.diff ζ
  obtain ⟨G,hG⟩ := hf.isExactOn_ball
  have hd := zbp hf.continuousOn hG zl.le vhk (fun _ => zhe)
  have ht := zbp hf.continuousOn hG zl.le zai (fun _ => top_mem)
  have hv := zbp hf.continuousOn hG (neg_nonpos.mpr zl.le)
    (vbd span) (fun _ => left_mem)
  rw [one_mul,Complex.ofReal_zero] at ht
  rw [zk] at hv
  rw [segment,up,hd,ht,hv,diag_zero,vcb]
  ring
lemma wc.xhj (h : wc B N ζ) (hd : zbd N) :
    (∫ z, vq N ζ z) = 2 * (segment N ζ + zay (res N ζ) span span) := by
  rw [h.vgh,hd.xhh,← h.zht,upper]
  ring
def zo (B : ℝ) := xcz B + ‖(8:ℂ)*π*I‖ * (100*wao B)
theorem wc.zgd (h : wc B N ζ) (hd : zbd N) :
    ‖tail N ζ (ve N) - 8 * π * I * segment N ζ‖ ≤
      zo B * Real.exp (-(106/100)*N) := by
  have he := h.vhn h.xem
  rw [h.xhj hd] at he
  have hb := h.xei.2
  have hp : 0 < 100 * wao B := mul_pos (by norm_num) (zcg B)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(11/10)*N ≤ -(106/100)*N by linarith [h.pos])) hp.le)
  rw [show tail N ζ (ve N) - 8*π*I*segment N ζ =
    (tail N ζ (ve N) - 4*π*I*(2*(segment N ζ + zay (res N ζ) span span))) +
      8*π*I*zay (res N ζ) span span by ring]
  refine (norm_add_le _ _).trans ?_
  rw [zo,add_mul,mul_assoc ‖(8:ℂ)*π*I‖,norm_mul]
  exact add_le_add he (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
def J (r : ℝ) := direction^2 * dslope (dslope L 0) 0 (diag r)
def W (r : ℝ) := direction * dslope Complex.tanh 0 (diag r)
def was := dslope (fun z : ℂ => Complex.log (1+z)) 0
lemma xde : direction^2 = -2*I := by
  rw [direction,sub_sq,Complex.I_sq]
  ring
lemma zcx : direction ≠ 0 := by
  intro he
  have h := xde
  simp [he] at h
@[simp] lemma vif : J 0 = -I := by
  rw [J,diag_zero,dslope_same,wgj,xde]
  ring
@[simp] lemma vit : W 0 = direction := by
  rw [W,diag_zero,dslope_same,xca,mul_one]
lemma xfh : HasDerivAt (fun z : ℂ => Complex.log (1+z)) 1 0 := by
  exact (((hasDerivAt_id' (0:ℂ)).const_add 1).clog (by simp)).congr_deriv (by simp)
@[simp] lemma vfw : was 0 = 1 := by
  rw [was,dslope_same,xfh.deriv]
lemma xgm (w : ℂ) : w * was w = Complex.log (1+w) := by
  rw [was,vad,add_zero,Complex.log_one,sub_zero]
lemma xin (r : ℝ) : (r:ℂ)^2 * J r = L (diag r) := by
  have h₀ : dslope L 0 0 = 0 := by rw [dslope_same,vhe xaj,Complex.tanh_zero]
  rw [J,← mul_assoc,← mul_pow,← diag,sq, mul_assoc,vad,h₀,sub_zero,
    vad,zbn,sub_zero]
lemma xiy (r : ℝ) : (r:ℂ) * W r = Complex.tanh (diag r) := by
  rw [W,← mul_assoc,← diag,vad,Complex.tanh_zero,sub_zero]
variable {r : ℝ}
lemma wbl : Continuous diag := by unfold diag; fun_prop
lemma vhu (hr : 0 ≤ r) : ContinuousAt J r := by
  have h := (Complex.differentiableOn_dslope (xw.mem_nhds xaj)).mpr vdt
  exact continuousAt_const.mul
    ((h.differentiableAt (xw.mem_nhds (vdd hr))).continuousAt.comp
      wbl.continuousAt)
lemma vib (hr : 0 ≤ r) : ContinuousAt W r := by
  have h := (Complex.differentiableOn_dslope (f:=Complex.tanh)
    (xw.mem_nhds xaj)).mpr fun _ hz => (wff hz).differentiableWithinAt
  exact continuousAt_const.mul
    ((h.differentiableAt (xw.mem_nhds (vdd hr))).continuousAt.comp
      wbl.continuousAt)
lemma wfv : ContinuousAt was 0 :=
  continuousAt_dslope_same.mpr xfh.differentiableAt
lemma vix (hr : 0 ≤ r) : (J r).im < 0 := by
  rcases hr.eq_or_lt with he|hp
  · rw [← he,vif,Complex.neg_im,Complex.I_im]; norm_num
  have hh := zhm hp
  rw [← xin,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero] at hh
  exact neg_of_mul_neg_right hh (sq_nonneg r)
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
abbrev Pair := ℂ × ℂ
def origin : Pair := (0, -I / π)
def factor (w : Pair) (r : ℝ) := 1 + w.1 * L (diag r)
def damp (w : Pair) (r : ℝ) := Complex.exp (-(diag r)^2 * w.1 / (4 * factor w r))
def phase (w : Pair) (r : ℝ) :=
  J r * w.2 * was (w.1 * L (diag r))
@[simp] lemma wit (r : ℝ) : factor origin r = 1 := by simp [factor,origin]
@[simp] lemma vhb (r : ℝ) : damp origin r = 1 := by simp [damp,origin]
lemma zda (r : ℝ) : phase origin r = J r * (-I) / π := by
  rw [phase,origin]
  simp only [zero_mul,vfw,mul_one,mul_div_assoc]
lemma vcc (r : ℝ) : (phase origin r).re = (J r).im / π := by
  rw [zda,Complex.div_ofReal_re,mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg]
@[simp] lemma vhr : phase origin 0 = -1/π := by
  rw [zda,vif,neg_mul_neg,Complex.I_mul_I]
variable {r : ℝ}
lemma zfi (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => p.1.1 * L (diag p.2)) (origin,r) :=
  (continuous_fst.comp continuous_fst).continuousAt.mul
    ((vdf (vdd hr)).continuousAt.comp (x:=(origin,r)) (f:=fun p : Pair × ℝ => diag p.2)
      (wbl.comp continuous_snd).continuousAt)
lemma vdr (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => factor p.1 p.2) (origin,r) :=
  continuousAt_const.add (zfi hr)
lemma zfg (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => damp p.1 p.2) (origin,r) := by
  have hd := ((wbl.comp continuous_snd).continuousAt (x:=(origin,r))).pow 2
  exact ((hd.neg.mul (continuous_fst.comp continuous_fst).continuousAt).div
    (continuousAt_const.mul (vdr hr)) (by norm_num)).cexp
lemma zem (hr : 0 ≤ r) :
    ContinuousAt (fun p : Pair × ℝ => phase p.1 p.2) (origin,r) := by
  have hL : ContinuousAt was (origin.1 * L (diag r)) := by
    simp only [origin,zero_mul]; exact wfv
  have h₁ : ContinuousAt (fun p : Pair × ℝ => J p.2) (origin,r) :=
    (vhu hr).comp (x:=(origin,r)) (f:=Prod.snd) continuous_snd.continuousAt
  have h₂ : ContinuousAt (fun p : Pair × ℝ => p.1.2) (origin,r) := by fun_prop
  have h₃ : ContinuousAt (fun p : Pair × ℝ => was (p.1.1 * L (diag p.2))) (origin,r) :=
    hL.comp (x:=(origin,r)) (f:=fun p : Pair × ℝ => p.1.1 * L (diag p.2)) (zfi hr)
  exact (h₁.mul h₂).mul h₃
def xet (δ : ℝ) (w : Pair) :=
  ∀ r ∈ Icc 0 span, (phase w r).re < -δ ∧ 0 < (factor w r).re ∧ ‖damp w r‖ < 2
private lemma vgo :
    ∃ δ > 0, ∀ r ∈ Icc 0 span, (phase origin r).re < -δ := by
  have hc : ContinuousOn (fun r => -(phase origin r).re) (Icc 0 span) := by
    intro r hr
    simp_rw [vcc]
    exact ((Complex.continuous_im.continuousAt.comp (vhu hr.1)).div_const π).neg.continuousWithinAt
  obtain ⟨ε,hε,hb⟩ := isCompact_Icc.exists_forall_le' hc (a:=0)
    (fun r hr => by
      rw [vcc,neg_pos]
      exact div_neg_of_neg_of_pos (vix hr.1) Real.pi_pos)
  exact ⟨ε/2,by positivity,fun r hr => by linarith [hb r hr]⟩
private lemma vgs {δ : ℝ} (hr : 0 ≤ r) (h : (phase origin r).re < -δ) :
    ∀ᶠ p : Pair × ℝ in 𝓝 (origin,r), (phase p.1 p.2).re < -δ ∧
      0 < (factor p.1 p.2).re ∧ ‖damp p.1 p.2‖ < 2 := by
  have h₁ : ContinuousAt (fun p : Pair × ℝ => (phase p.1 p.2).re) (origin,r) :=
    Complex.continuous_re.continuousAt.comp (zem hr)
  have h₂ : ContinuousAt (fun p : Pair × ℝ => (factor p.1 p.2).re) (origin,r) :=
    Complex.continuous_re.continuousAt.comp (vdr hr)
  have h₃ : ContinuousAt (fun p : Pair × ℝ => ‖damp p.1 p.2‖) (origin,r) :=
    (zfg hr).norm
  apply Filter.Eventually.and
  · exact h₁.eventually_lt continuousAt_const h
  apply Filter.Eventually.and
  · exact continuousAt_const.eventually_lt h₂ (show 0 < (factor origin r).re by simp)
  · exact h₃.eventually_lt continuousAt_const (show ‖damp origin r‖ < 2 by norm_num)
lemma tube {P : Pair → ℝ → Prop}
    (h : ∀ r ∈ Icc 0 span, ∀ᶠ p : Pair × ℝ in 𝓝 (origin,r), P p.1 p.2) :
    ∀ᶠ w in 𝓝 origin, ∀ r ∈ Icc 0 span, P w r := by
  let S : Set (Pair × ℝ) := {p | P p.1 p.2}
  have hi : ({origin} : Set Pair) ×ˢ Icc 0 span ⊆ interior S := by
    rintro ⟨w,r⟩ ⟨hw,hr⟩
    have he : w = origin := hw
    subst w
    exact mem_interior_iff_mem_nhds.mpr (h r hr)
  obtain ⟨U,V,hu,_,ho,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hi
  filter_upwards [hu.eventually_mem (ho (mem_singleton origin))] with w hw r hr
  exact interior_subset (s:=S) (hs (show (w,r) ∈ U ×ˢ V from ⟨hw,hv hr⟩))
theorem vet : ∃ δ > 0, ∀ᶠ w in 𝓝 origin, xet δ w := by
  obtain ⟨δ,hδ,h⟩ := vgo
  refine ⟨δ,hδ,?_⟩
  unfold xet
  apply tube
  exact fun r hr => vgs hr.1 (h r hr)
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N δ t r : ℝ} {ζ : ℂ}
def offset (N : ℝ) : ℂ := N - π*I
def args (N : ℝ) (ζ : ℂ) : Pair := ((offset N)⁻¹, expo ζ * (offset N)⁻¹ / N)
def lead (N : ℝ) (ζ : ℂ) := pole N 0 ^ expo ζ
def normal (N : ℝ) (ζ : ℂ) := ((N:ℂ) * √N) / lead N ζ
lemma wfl (N : ℝ) : offset N ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [offset] at hi
lemma vdb (N : ℝ) : pole N 0 = 2 * offset N := by rw [pole,zbn,add_zero,offset]
lemma wbe (N : ℝ) : pole N 0 ≠ 0 := by
  rw [vdb]; exact mul_ne_zero (by norm_num) (wfl N)
lemma vbn (hN : 0 < N) : 0 < (pole N 0).re := by
  rw [xck,zbn,Complex.zero_re,add_zero]; positivity
lemma xio (N : ℝ) (ζ : ℂ) : lead N ζ ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (wbe N))
lemma wgf (N : ℝ) (ζ : ℂ) (r : ℝ) :
    pole N (diag r) = pole N 0 * factor (args N ζ) r := by
  rw [vdb,factor,args]
  change _ = 2*offset N * (1 + (offset N)⁻¹ * L (diag r))
  have he : pole N (diag r) = 2 * (offset N + L (diag r)) := by
    rw [pole,offset]; ring
  rw [he]
  have h := wfl N
  field_simp
lemma log_prod {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a*b) = Complex.log a + Complex.log b := by
  have ha' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl ha))
  have hb' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hb))
  exact Complex.log_mul (by intro h; simp [h] at ha) (by intro h; simp [h] at hb)
    ⟨by linarith,by linarith⟩
lemma via (hN : 0 < N) (ζ : ℂ) (r : ℝ) :
    (N:ℂ)*r^2*phase (args N ζ) r = Complex.log (factor (args N ζ) r) * expo ζ := by
  rw [phase,factor,← xgm]
  have hn := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [← xin]
  simp only [args]
  field_simp
lemma power_mul (hN : 0 < N) (h : xet δ (args N ζ)) (hr : r ∈ Icc 0 span) :
    pole N (diag r) ^ expo ζ =
      lead N ζ * Complex.exp (N*r^2*phase (args N ζ) r) := by
  have hp := (h r hr).2.1
  have hf : factor (args N ζ) r ≠ 0 := by intro he; simp [he] at hp
  rw [wgf N ζ r,Complex.cpow_def_of_ne_zero (mul_ne_zero (wbe N) hf),
    log_prod (vbn hN) hp,add_mul,Complex.exp_add,lead,
    Complex.cpow_def_of_ne_zero (wbe N),via hN ζ r]
lemma vip (N : ℝ) (ζ : ℂ) (r : ℝ) :
    Complex.exp (-(diag r)^2 / (2*pole N (diag r))) = damp (args N ζ) r := by
  rw [wgf N ζ r,vdb,damp]
  congr 1
  change _ = -(diag r)^2 * (offset N)⁻¹ / (4 * factor (args N ζ) r)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev,mul_inv_rev]
  ring
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N δ t r : ℝ} {ζ : ℂ}
def zax (N : ℝ) (ζ : ℂ) :=
  (Ioc 0 (span * √N)).indicator (fun t => (N:ℂ)/lead N ζ * res N ζ (diag (t/√N)))
lemma wcr (hN : 0 < N) (ht : t ∈ Ioc 0 (span * √N)) :
    t / √N ∈ Icc 0 span :=
  ⟨div_nonneg ht.1.le (Real.sqrt_nonneg _),(div_le_iff₀ (by positivity)).mpr ht.2⟩
lemma zbd.xha (hd : zbd N) (hN : 0 < N) (ζ : ℂ) :
    AEStronglyMeasurable (zax N ζ) volume := by
  apply (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
  have hc := (hd.diff ζ).continuousOn
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
  exact continuousOn_const.mul (hc.comp (wbl.comp
    (continuous_id'.div_const √N)).continuousOn (fun _ ht => zhe (wcr hN ht)))
lemma wet (hN : 0 < N) (ζ : ℂ) :
    normal N ζ * segment N ζ = direction * ∫ t in Ioi (0:ℝ), zax N ζ t := by
  have hs := Real.sqrt_pos_of_pos hN
  have hm := mul_pos zl hs
  rw [zax,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hm.le]
  erw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_div (a:=(0:ℝ)) (b:=span*√N)
    (fun r : ℝ => res N ζ (diag r)) hs.ne'
  rw [zero_div,mul_div_cancel_right₀ _ hs.ne'] at he
  erw [Complex.real_smul] at he
  erw [he,normal,segment]
  ring
lemma vfl (hN : 0 < N) (t : ℝ) : (N:ℂ) * ((t/√N:ℝ):ℂ)^2 = (t:ℂ)^2 := by
  have he : N * (t/√N)^2 = t^2 := by rw [div_pow,Real.sq_sqrt hN.le,mul_div_cancel₀ _ hN.ne']
  exact_mod_cast he
def shape (t : ℝ) (w : Pair) (r : ℝ) :=
  (t:ℂ)^2 * Complex.exp ((t:ℂ)^2 * phase w r) * W r ^ 2 * damp w r
lemma wfj (hN : 0 < N) (h : xet δ (args N ζ)) (ht : t ∈ Ioc 0 (span*√N)) :
    zax N ζ t = shape t (args N ζ) (t/√N) := by
  rw [zax,indicator_of_mem ht,res,power_mul hN h (wcr hN ht),
    vfl hN t,vip N ζ,← xiy,shape]
  have hl := xio N ζ
  have hs := vfl hN t
  rw [mul_pow]
  calc
    _ = ((N:ℂ) * ((t/√N:ℝ):ℂ)^2) *
        Complex.exp ((t:ℂ)^2 * phase (args N ζ) (t/√N)) * W (t/√N)^2 *
        damp (args N ζ) (t/√N) := by field_simp
    _ = _ := by rw [hs]
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N δ t C : ℝ} {ζ : ℂ}
def quad (b t : ℝ) := t^2 * Real.exp (-b*t^2)
lemma wfy (hb : 0 < δ) : IntegrableOn (quad δ) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
    (by norm_num : (-1:ℝ) < 2)
  simp only [Real.rpow_two] at h; exact h
lemma zil (hb : 0 < δ) : 0 < ∫ t in Ioi (0:ℝ), quad δ t := by
  have h₁ : 0 ≤ᶠ[ae (volume.restrict (Ioi (0:ℝ)))] quad δ :=
    ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae h₁ (wfy hb)).mpr
  refine (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a:=(0:ℝ)))).trans_le (measure_mono ?_)
  intro t ht
  have hp : 0 < t := ht
  exact ⟨show quad δ t ≠ 0 by unfold quad; positivity,ht⟩
lemma xir : ∃ C, ∀ r ∈ Icc 0 span, ‖W r‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn
    (fun _ hr => (vib hr.1).continuousWithinAt)
lemma xgl (hN : 0 < N) (h : xet δ (args N ζ))
    (hC : ∀ r ∈ Icc 0 span, ‖W r‖ ≤ C) (t : ℝ) :
    ‖zax N ζ t‖ ≤ (C^2*2) * quad δ t := by
  by_cases ht : t ∈ Ioc 0 (span*√N)
  · have hr := wcr hN ht
    have hh := h _ hr
    rw [wfj hN h ht,shape,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Complex.norm_exp,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_pow]
    have he : Real.exp (t^2 * (phase (args N ζ) (t/√N)).re) ≤ Real.exp (-δ*t^2) := by
      rw [Real.exp_le_exp,mul_comm (-δ)]
      exact mul_le_mul_of_nonneg_left hh.1.le (sq_nonneg t)
    have hw : ‖W (t/√N)‖^2 ≤ C^2 := by gcongr; exact hC _ hr
    calc
      _ ≤ t^2 * Real.exp (-δ*t^2) * C^2 * 2 := by gcongr; exact hh.2.2.le
      _ = _ := by rw [quad]; ring
  · rw [zax,indicator_of_notMem ht,norm_zero,quad]
    positivity
lemma xhr (t : ℝ) : ContinuousAt (fun p : Pair × ℝ => shape t p.1 p.2) (origin,0) := by
  have hw : ContinuousAt (fun p : Pair × ℝ => W p.2) (origin,0) :=
    (vib le_rfl).comp (x:=(origin,0)) (f:=Prod.snd) continuous_snd.continuousAt
  have he := (continuousAt_const (y:=(t:ℂ)^2)).mul (zem (le_refl 0))
  exact ((continuousAt_const.mul he.cexp).mul (hw.pow 2)).mul (zfg le_rfl)
lemma zhq (t : ℝ) : shape t origin 0 = direction^2 * (quad (1/π) t : ℂ) := by
  rw [shape,vhr,vit,vhb,quad,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,show (t:ℂ)^2 * (-1/π) = -(1/π:(ℂ)) * t^2 by ring]
  ring
def wba := direction * ∫ t in Ioi (0:ℝ), shape t origin 0
lemma wgb : wba ≠ 0 := by
  unfold wba
  simp_rw [zhq]
  erw [integral_const_mul,integral_ofReal (𝕜:=ℂ)]
  exact mul_ne_zero zcx (mul_ne_zero (pow_ne_zero _ zcx)
    (Complex.ofReal_ne_zero.mpr (zil (by positivity)).ne'))
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {ι : Type*} {l : Filter ι} {n : ι → ℝ} {ξ : ι → ℂ}
lemma xgc (hn : Tendsto n l atTop)
    (ha : Tendsto (fun i => args (n i) (ξ i)) l (𝓝 origin))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i => zax (n i) (ξ i) t) l (𝓝 (shape t origin 0)) := by
  have hs : Tendsto (fun i => √(n i)) l atTop := Real.tendsto_sqrt_atTop.comp hn
  have hr := hs.const_div_atTop t
  have hc := (xhr t).tendsto.comp (ha.prodMk_nhds hr)
  obtain ⟨δ,_,hd⟩ := vet
  refine hc.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),ha.eventually hd,
    (hs.const_mul_atTop zl).eventually (eventually_ge_atTop t)] with i hi hw hb
  exact (wfj hi hw ⟨ht,hb⟩).symm
theorem vfq [l.IsCountablyGenerated] (hn : Tendsto n l atTop)
    (ha : Tendsto (fun i => args (n i) (ξ i)) l (𝓝 origin)) :
    Tendsto (fun i => normal (n i) (ξ i) * segment (n i) (ξ i)) l (𝓝 wba) := by
  obtain ⟨δ,hδ,hd⟩ := vet
  obtain ⟨C,hC⟩ := xir
  have hp := hn.eventually (eventually_gt_atTop 0)
  have hi : Tendsto (fun i => ∫ t in Ioi (0:ℝ), zax (n i) (ξ i) t)
      l (𝓝 (∫ t in Ioi (0:ℝ), shape t origin 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun i => zax (n i) (ξ i)) (fun t => (C^2*2)*quad δ t) ?_ ?_
      ((wfy hδ).const_mul _) ?_
    · filter_upwards [hp,hn.eventually zcd] with i hi hD
      exact (hD.xha hi _).restrict
    · filter_upwards [hp,ha.eventually hd] with i hi hw
      exact ae_of_all _ (xgl hi hw hC)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => xgc hn ha t ht
  exact (hi.const_mul direction).congr' (hp.mono fun i hi => (wet hi _).symm)
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
abbrev Param := ℝ × ℂ
def Box (B T : ℝ) (p : Param) :=
  |p.2.re-p.1^2/π| ≤ T ∧ |p.2.im| ≤ B
def frame (B T : ℝ) : Filter Param := comap Prod.fst atTop ⊓ 𝓟 {p | Box B T p}
variable {B T : ℝ}
instance : (frame B T).IsCountablyGenerated := by unfold frame; infer_instance
lemma xhv {P : Param → Prop} (h : ∀ᶠ p in frame B T, P p) :
    ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.re-N^2/π| ≤ T → |ζ.im| ≤ B → P (N,ζ) := by
  rw [frame,eventually_inf_principal,eventually_comap] at h
  exact h.mono fun N hN ζ hr hi => hN (N,ζ) rfl ⟨hr,hi⟩
lemma zap : Tendsto Prod.fst (frame B T) atTop := tendsto_inf_left tendsto_comap
lemma wcy : ∀ᶠ p in frame B T, 0 < p.1 := zap.eventually (eventually_gt_atTop 0)
lemma zdb : ∀ᶠ p in frame B T, Box B T p :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
lemma wgm : Tendsto (fun p : Param => p.1^2) (frame B T) atTop :=
  (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp zap
lemma xdg : ∀ᶠ p in frame B T, wc B p.1 p.2 := by
  filter_upwards [zdb,zap.eventually (eventually_ge_atTop 10000),
    wgm.eventually (eventually_ge_atTop (100*π*T))] with p hp hn hs
  refine ⟨hn,?_,hp.2⟩
  have he := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hp.1).2 Real.pi_pos.le
  rw [mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne'] at he
  linarith
lemma Box.vhi {p : Param} (h : Box B T p) :
    ‖expo p.2 - (p.1:ℂ)^2 * (-I/π)‖ ≤ B+T+1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,whc,vhd,← Complex.ofReal_pow,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofReal_re,
    Complex.div_ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  have he : |-p.2.re - (p.1^2 * (-1/π) + 0 * (-0/π))| ≤ T := by
    rw [show -p.2.re - (p.1^2 * (-1/π) + 0 * (-0/π)) = -(p.2.re-p.1^2/π) by ring,abs_neg]
    exact h.1
  have hi := abs_sub_le p.2.im 0 (1/2)
  norm_num at hi he ⊢
  linarith [h.2]
lemma whj :
    Tendsto (fun p : Param => expo p.2 / (p.1:ℂ)^2) (frame B T) (𝓝 (-I/π)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (wgm.const_div_atTop (B+T+1))
  filter_upwards [wcy,zdb] with p hp hb
  have hn : (p.1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [div_sub' (pow_ne_zero 2 hn),norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hb.vhi (sq_nonneg _)
lemma vis {N : ℝ} (hN : 0 < N) (ζ : ℂ) :
    args N ζ =
      ((N:ℂ)⁻¹ / (1-π*I*(N:ℂ)⁻¹), expo ζ / (N:ℂ)^2 / (1-π*I*(N:ℂ)⁻¹)) := by
  have hn := Complex.ofReal_ne_zero.mpr hN.ne'
  have he : 1-π*I*(N:ℂ)⁻¹ = offset N / N := by
    rw [offset,sub_div,div_self hn,div_eq_mul_inv]
  rw [he,args]
  congr 1 <;> rw [div_div_eq_mul_div] <;> field_simp
lemma zhl :
    Tendsto (fun p : Param => args p.1 p.2) (frame B T) (𝓝 origin) := by
  have hi : Tendsto (fun p : Param => (p.1:ℂ)⁻¹) (frame B T) (𝓝 0) := by
    simpa only [Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_zero]
      using ((zap (B:=B) (T:=T)).inv_tendsto_atTop).ofReal
  have hu : Tendsto (fun p : Param => 1-π*I*(p.1:ℂ)⁻¹) (frame B T) (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (hi.const_mul (π*I)).const_sub 1
  have ht := (hi.div hu one_ne_zero).prodMk_nhds (whj.div hu one_ne_zero)
  rw [zero_div,div_one] at ht
  exact ht.congr' (wcy.mono fun p hp => (vis hp p.2).symm)
lemma xfr :
    Tendsto (fun p : Param => normal p.1 p.2 * segment p.1 p.2)
      (frame B T) (𝓝 wba) :=
  vfq zap zhl
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {N B T : ℝ} {ζ : ℂ} {k : ℕ}
lemma whm (hN : 0 < N) : -π/N ≤ (pole N 0).arg := by
  have hp := vbn hN
  have hi : (pole N 0).im = -2*π := by rw [xdk,zbn,Complex.zero_im]; ring
  have hr : (pole N 0).re = 2*N := by rw [xck,zbn,Complex.zero_re,add_zero]
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hp))
  have ht := Real.le_tan (x:=-(pole N 0).arg)
    (neg_nonneg.mpr (Complex.arg_neg_iff.mpr (by rw [hi]; linarith [Real.pi_pos])).le)
    (by linarith)
  rw [Real.tan_neg,Complex.tan_arg,hi,hr] at ht
  refine le_trans (show -π/N = (-2*π)/(2*N) by ring).le ?_
  exact neg_le_neg_iff.mp ht
lemma wc.xhb (h : wc B N ζ)
    (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    -N-1 ≤ ζ.re * (pole N 0).arg := by
  have he := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp ht).1 Real.pi_pos.le
  rw [mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne'] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (whm h.pos) h.omega.le)
  rw [← mul_div_assoc,le_div_iff₀ h.pos]
  linarith
lemma wc.vdh (h : wc B N ζ) :
    1 ≤ ‖pole N 0‖ ∧ ‖pole N 0‖ ≤ N^2 := by
  have hi : (pole N 0).im = -2*π := by rw [xdk,zbn,Complex.zero_im]; ring
  have hr : (pole N 0).re = 2*N := by rw [xck,zbn,Complex.zero_re,add_zero]
  constructor
  · exact le_trans (by linarith [h.xc]) (Complex.re_le_norm _)
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (vbn h.pos),hr,hi,abs_of_neg (by linarith [Real.pi_pos])]
    nlinarith [h.xc,Real.pi_lt_four]
lemma wc.xic (h : wc B N ζ) (hk : 2*(B+1)+1 ≤ (k:ℝ))
    (hl : 1 ≤ Real.log N) (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    -(N + k*Real.log N) ≤ Real.log ‖pole N 0‖ * (ζ.im-1/2) + ζ.re * (pole N 0).arg := by
  have hb : 0 ≤ B := (abs_nonneg _).trans h.band
  have hu := Real.log_le_log (one_pos.trans_le h.vdh.1) h.vdh.2
  rw [Real.log_pow] at hu
  norm_num at hu
  have hm : -(2*Real.log N * (B+1)) ≤ Real.log ‖pole N 0‖ * (ζ.im-1/2) := by
    calc
      _ ≤ -(Real.log ‖pole N 0‖ * (B+1)) := neg_le_neg
        (mul_le_mul_of_nonneg_right hu (by positivity))
      _ = Real.log ‖pole N 0‖ * (-(B+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h.band).1])
        (Real.log_nonneg h.vdh.1)
  linarith [h.xhb ht hn,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log N)]
lemma wc.vgb (h : wc B N ζ) (hk : 2*(B+1)+1 ≤ (k:ℝ))
    (hl : 1 ≤ Real.log N) (ht : |ζ.re-N^2/π| ≤ T) (hn : π*T ≤ N) :
    ‖normal N ζ‖ ≤ N^(k+2) * Real.exp N := by
  have hp := h.pos
  have hi : ‖lead N ζ‖⁻¹ ≤ Real.exp N * N^k := by
    rw [lead,xfl (wbe N),← Real.exp_neg]
    calc
      _ ≤ Real.exp (N + k*Real.log N) := Real.exp_le_exp.mpr
        (by linarith [h.xic hk hl ht hn])
      _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
  have hs : √N ≤ N := by nlinarith [Real.sq_sqrt hp.le,h.xc]
  rw [normal,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _),
    div_eq_mul_inv]
  calc
    _ ≤ (N*N) * (Real.exp N * N^k) := by gcongr
    _ = _ := by rw [pow_add]; ring
lemma wdh (hk : 2*(B+1)+1 ≤ (k:ℝ)) :
    ∀ᶠ p in frame B T, ‖normal p.1 p.2‖ ≤ p.1^(k+2) * Real.exp p.1 := by
  have hl : Tendsto (fun p : Param => Real.log p.1) (frame B T) atTop :=
    Real.tendsto_log_atTop.comp zap
  filter_upwards [zdb,xdg,hl.eventually (eventually_ge_atTop 1),
    zap.eventually (eventually_ge_atTop (π*T))] with p hp hw hlog hn
  exact hw.vgb hk hlog hp.1 hn
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
open Complex (I)
variable {B T : ℝ}
lemma vea (k : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => C * x^k * Real.exp (-(c*x))) atTop (𝓝 0) := by
  have hc' : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hc').const_mul (C/c^k)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun x => by simp only [Function.comp_apply,mul_pow]; field_simp)
lemma vgv :
    Tendsto (fun p : Param => normal p.1 p.2 *
      (tail p.1 p.2 (ve p.1) - 8*π*I * segment p.1 p.2)) (frame B T) (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(B+1)+1)
  have hm := (vea (k+2) |zo B| (by norm_num : (0:ℝ) < 6/100)).comp
    (zap (B:=B) (T:=T))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [xdg,wdh hk,zap.eventually zcd]
    with p hw hn hd
  rw [norm_mul]
  have hp := hw.pos
  refine (mul_le_mul hn (hw.zgd hd) (norm_nonneg _) (by positivity)).trans ?_
  simp only [Function.comp_apply]
  calc
    _ = zo B * p.1^(k+2) * (Real.exp p.1 * Real.exp (-(106/100)*p.1)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add,show p.1 + -(106/100)*p.1 = -(6/100*p.1) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_nonneg _)
theorem whr :
    Tendsto (fun p : Param => normal p.1 p.2 * tail p.1 p.2 (ve p.1))
      (frame B T) (𝓝 (8*π*I * wba)) := by
  have h := (vgv (B:=B) (T:=T)).add (xfr.const_mul (8*π*I))
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)
lemma wft : 8*π*I * wba ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) wgb
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Mellin
private lemma vgj {N : ℝ} (hN : 0 < N) (k : ℕ) :
    N^k * Real.exp N * (Real.exp (-N) / N^(k+1)) = 1/N := by
  rw [Real.exp_neg,pow_succ]
  field_simp
theorem lower (B T : ℝ) :
    ∃ K : ℕ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ,
      |ζ.re-N^2/π| ≤ T → |ζ.im| ≤ B → Real.exp (-N) / N^K ≤ ‖tail N ζ (ve N)‖ := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(B+1)+1)
  refine ⟨k+2+1,xhv (B:=B) (T:=T)
    (P:=fun p => Real.exp (-p.1) / p.1^(k+2+1) ≤ ‖tail p.1 p.2 (ve p.1)‖) ?_⟩
  have ha := (zap (B:=B) (T:=T)).const_div_atTop 1
  have ht := ha.eventually_lt whr.norm (norm_pos_iff.mpr wft)
  filter_upwards [wcy,wdh hk,ht] with p hp hn hs
  rw [norm_mul] at hs
  refine le_of_lt (lt_of_mul_lt_mul_left ?_ (norm_nonneg (normal p.1 p.2)))
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq
    (vgj hp (k+2))) hs
end MMSE.Inverse.Mellin
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Mellin
variable {k : ℕ} {d C K N x y t β : ℝ} {s ζ : ℂ} {F : ℂ → ℂ}
variable {p : Pattern k d}
private lemma wdl {c : ℝ} (hc : 0 < c) (A : ℝ) (j : ℕ) :
    ∀ᶠ N : ℝ in atTop,
      Real.exp (-2*N) / N^(j+1) + A * N^5 * Real.exp (-9*N/4) ≤
        c * Real.exp (-N) * (Real.exp (-N) / N^j) := by
  have h₁ : Tendsto (fun N : ℝ => 1/N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun N : ℝ => N^(j+5) * Real.exp (-(1/4)*N)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j+5:ℕ):ℝ) (1/4) (by norm_num)
  have hl := h₁.add (h₂.const_mul A)
  rw [mul_zero,add_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℝ),hl.eventually (gt_mem_nhds hc)] with N hN h
  have he : Real.exp (-9*N/4) = Real.exp (-2*N) * Real.exp (-(1/4)*N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (-2*N) = Real.exp (-N) * Real.exp (-N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (1/N + A*(N^(j+5)*Real.exp (-(1/4)*N))) * (Real.exp (-2*N) / N^j) := by
      rw [he,pow_succ N j,pow_add N j 5]
      field_simp
    _ ≤ c * (Real.exp (-2*N) / N^j) := mul_le_mul_of_nonneg_right h.le (by positivity)
    _ = _ := by rw [he']; ring
lemma wed (p : Pattern k d) (N : ℝ) :
    ‖p.wv N‖ = (2*p.base.w 1 / √(2*π)) * Real.exp (-N) := by
  rw [wv,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (p.xd N).le,Real.norm_of_nonneg (Real.sqrt_nonneg _),tiny]
  ring
theorem vgm (p : Pattern k d) (hk : 2*(K+2) < (k:ℝ)) :
    ∃ J : ℕ, ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ,
      |ζ.re-N^2/π| ≤ K → |ζ.im| ≤ K → Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖ := by
  obtain ⟨C,hC,hN⟩ := p.xt
  obtain ⟨j,hj⟩ := Mellin.lower K K
  have hw := p.base.pos 1 p.pos
  have hc : 0 < 2*p.base.w 1 / √(2*π) := by positivity
  refine ⟨j+1,?_⟩
  filter_upwards [hN,hj,vek hC K,wdl hc (p.wcp C K) j]
    with N hr hlo htilt hm
  intro ζ h₁ h₂
  have hu := hr.xfz hk (htilt ζ h₁ h₂)
  have hl := mul_le_mul_of_nonneg_left (hlo ζ h₁ h₂) (norm_nonneg (p.wv N))
  rw [← norm_mul, p.wed] at hl
  have he := norm_sub_norm_le (p.wv N * Mellin.tail N ζ (ve N)) (p.score N ζ)
  rw [norm_sub_rev] at he
  linarith
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}
open scoped ComplexConjugate
lemma xfy (p : Pattern k d) (N : ℝ) (ζ : ℂ) :
    p.score N (-conj ζ) = conj (p.score N ζ) := by
  erw [score,score,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring_nf
lemma weg (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ)) :
    ∃ J : ℕ, ∀ᶠ N : ℝ in atTop, ∀ j : ℝ, N^2/π = |j| → ∀ ζ : ℂ,
      |ζ.re-j| ≤ 200000 → |ζ.im| ≤ 100000 →
        Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖ := by
  obtain ⟨J,hJ⟩ := p.vgm hk
  refine ⟨J,hJ.mono ?_⟩
  intro N hn j hj ζ hr hi
  rcases le_total 0 j with h|h
  · exact hn ζ (by rw [hj,abs_of_nonneg h]; linarith) (by linarith)
  · have hb := hn (-conj ζ) (by
      rw [hj, abs_of_nonpos h, Complex.neg_re, Complex.conj_re, neg_sub_neg, abs_sub_comm]
      linarith) (by simp only [Complex.neg_im,Complex.conj_im,neg_neg]; linarith)
    rwa [p.xfy,Complex.norm_conj] at hb
lemma xbg (J : ℕ) {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, (A*L)^J ≤ Real.exp (L/b) := by
  have ht : Tendsto (fun L : ℝ => A*L) atTop atTop := tendsto_id.const_mul_atTop hA
  filter_upwards [ht.eventually (wbu J (mul_pos hA hb))] with L h
  rw [show -(A*L)/(A*b) = -(L/b) by field_simp,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at h
  exact h
lemma wen (hL : 0 ≤ L) (hj : |j| ≤ 61000*L^2) : √(π*|j|) ≤ 500*L := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg j),sq_nonneg L]
lemma wfr (hN : 0 < N) (hj : N = √(π*|j|))
    (hJ : N^J ≤ Real.exp (L/100))
    (hs : Real.exp (-2*N) / N^J ≤ ‖p.score N ζ‖) :
    p.score N ζ ≠ 0 ∧ ‖(p.score N ζ)⁻¹‖ ≤ cost j * Real.exp (L/100) := by
  have hx : 0 < Real.exp (-2*N) / N^J := by positivity
  refine ⟨norm_pos_iff.mp (hx.trans_le hs), ?_⟩
  rw [norm_inv,← one_div]
  refine (one_div_le_one_div_of_le hx hs).trans ?_
  rw [one_div,inv_div,neg_mul,Real.exp_neg,div_inv_eq_mul,mul_comm,cost,← hj]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Complex (I)
variable {k J : ℕ} {d H L N M K R j B C h : ℝ} {ζ : ℂ} {p : Pattern k d}
theorem zfo (p : Pattern k d) (hk : 2*(250000+2) < (k:ℝ))
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℝ, |j| ≤ 61000*L^2 →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.vj H L j N₁ a₁ ∧ p.vj H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1 := by
  obtain ⟨J,hl⟩ := p.weg hk
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hl.and (ha.and
    ((eventually_ge_atTop H).and (eventually_gt_atTop (0:ℝ)))))
  filter_upwards [p.zet hk ha H (A^2/π), eventually_ge_atTop (0:ℝ),
    xbg J (by norm_num : (0:ℝ)<500) (by norm_num : (0:ℝ)<100)]
    with L hc hL he
  intro j hj
  rcases le_total |j| (A^2/π) with h|h
  · exact hc j h
  let N := √(π*|j|)
  have hN : A ≤ N := by
    rcases le_total A 0 with h'|h'
    · exact h'.trans (Real.sqrt_nonneg _)
    rw [div_le_iff₀ Real.pi_pos,mul_comm] at h
    exact (Real.le_sqrt h' (by positivity)).mpr h
  have hJ : N^2/π = |j| := by
    rw [show N^2 = π*|j| from Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨hlo,han,hH,hp⟩ := hA N hN
  have hu := wen hL hj
  have hv := (pow_le_pow_left₀ hp.le hu J).trans he
  have hb (z : ℂ) (hr : |z.re-j| ≤ 200000) (hi : |z.im| ≤ 100000) :=
    wfr hp (j:=j) rfl hv (hlo j hJ z hr hi)
  refine ⟨N,N,(p.score N)⁻¹,fun _ => 0,
    ⟨hH,hu,fun z hr hi => (han z (by linarith)).inv (hb z hr hi).1,
      fun z hr hi => (hb z hr hi).2⟩,⟨hH,hu,fun _ _ _ => analyticAt_const,?_⟩,?_⟩
  · intro z _ _
    exact (norm_zero (E:=ℂ)).le.trans (mul_nonneg (xm j).le (Real.exp_pos _).le)
  · intro z hr hi
    rw [Pi.inv_apply, zero_mul,add_zero,inv_mul_cancel₀ (hb z hr hi).1]
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open GaussianWindow
theorem zdc :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, ∃ j : Fin n → ℝ, ∃ χ : Fin n → ℂ → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧ (∀ i, wc L (j i) (χ i)) ∧
      (∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1) ∧
      ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),Pattern.xbg 2
    (by norm_num : (0:ℝ)<500) (by norm_num : (0:ℝ)<1000)] with L hL he
  let n := ⌈60000*L^2⌉₊
  have hl : 60000*L^2 ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) ≤ 61000*L^2 := by
    unfold n
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 60000*L^2 by positivity)]
  refine ⟨2*n,GaussianWindow.center n,fun i => cell (precision L) (GaussianWindow.center n i),?_,
    fun i => wgx (by linarith) ((wht n i).trans hu),
    vic (zao (by linarith)) n,fun _ hx => zfr hL hl hx⟩
  push_cast
  exact (show (2:ℝ)*n ≤ (500*L)^2 by nlinarith [sq_nonneg L]).trans he
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real Interval
namespace MMSE.Inverse
open Complex (I)
def zaq (L : ℝ) : Prop :=
  ∃ n : ℕ, ∃ t w : Fin n → ℝ,
    (n:ℝ) ≤ Real.exp (L/2000) ∧
    (∀ i, t i ∈ Icc 0 (L/10)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = L/10 ∧
    ∀ c : ℂ, ‖c‖ ≤ 10^7*L^2 →
      ‖(∫ v : ℝ in 0..(L/10), Complex.exp (c*v)) -
        ∑ i, (w i : ℂ)*Complex.exp (c*t i)‖ ≤ Real.exp (-10000*L)
structure zg (L j : ℝ) (f : ℂ → ℂ) : Prop where
  center : |j| ≤ 61000*L^2
  zs : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → AnalyticAt ℂ f z
  rect : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → ‖f z‖ ≤ Real.exp (3300*L)
  edge : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 → 199998 ≤ |z.re-j| →
    ‖f z‖ ≤ Real.exp (-4100*L)
  real : ∀ ω : ℝ, |ω-j| ≤ 200000 → ‖f ω‖ ≤ Real.exp (-(97/100)*L)
def wbj (L : ℝ) : Prop :=
  ∀ (j : ℝ) (f : ℂ → ℂ), zg L j f →
    ∃ n : ℕ, ∃ t : Fin n → ℝ, ∃ w : Fin n → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧
      (∀ i, |t i| ≤ L/10) ∧ (∑ i, ‖w i‖) ≤ Real.exp (-(95/100)*L) ∧
      ∀ ω : ℝ, |ω| ≤ 4000000*L^2 →
        ‖(if |ω-j| ≤ 200000 then f ω else 0) -
          ∑ i, w i * Complex.exp (-I*t i*ω)‖ ≤ Real.exp (-3000*L)
end MMSE.Inverse
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}
structure Band (p : Pattern m d) (H L : ℝ) : Prop where
  xc : 1000000 ≤ L
  xgw : wbj L
  score : ∀ N : ℝ, H ≤ N → N ≤ 500*L → ∀ ω : ℝ,
    cost ω * ‖p.score N ω‖ ≤ Real.exp (L/100)
  far : ∀ N : ℝ, H ≤ N → N ≤ 500*L → ∀ ω : ℝ, 4000000*L^2 ≤ |ω| →
    cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L)
structure Target (L : ℝ) (G : ℂ → ℂ) : Prop where
  zho : ∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)
  real : ∀ ω : ℝ, cost ω * ‖G ω‖ ≤ Real.exp (-L)
  far : ∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)
lemma Band.pos (h : Band p H L) : 0 < L := by linarith [h.xc]
def localized (χ G a : ℂ → ℂ) (z : ℂ) : ℂ := χ z * G z * a z
def part (p : Pattern m d) (L j N : ℝ) (f : ℂ → ℂ) (ω : ℝ) :=
  if |ω| ≤ 4000000*L^2 ∧ |ω-j| ≤ 200000 then f ω * p.score N ω else 0
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}
lemma xht (hL : 1000000 ≤ L) (h : |ω-j| ≤ 200000) :
    cost j ≤ cost ω * Real.exp (L/100) := by
  have hu : |j| ≤ |ω| + 200000 := by
    rw [abs_sub_comm] at h
    have hs := abs_add_le ω (j-ω)
    rw [add_sub_cancel] at hs
    linarith
  have hr : √(π*|j|) ≤ √(π*|ω|)+1000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le,Real.pi_lt_four,
      Real.sq_sqrt (show 0 ≤ π*|ω| by positivity),Real.sqrt_nonneg (π*|ω|)]
  rw [cost,cost,← Real.exp_add,Real.exp_le_exp]
  linarith
lemma xgs (hL : 0 ≤ L) (hj : |j| ≤ 61000*L^2) :
    cost j ≤ Real.exp (1000*L) := by
  rw [cost,Real.exp_le_exp]
  linarith [Pattern.wen hL hj]
lemma wbm (h : Band p H L) (hw : wc L j χ)
    (ha : p.vj H L j N a) {z : ℂ} (hr : |z.re-j| ≤ 200000)
    (hi : |z.im| ≤ 100000) :
    ‖a z‖ ≤ Real.exp (1001*L) := by
  refine (ha.bound z hr hi).trans ((mul_le_mul_of_nonneg_right
    (xgs h.pos.le hw.center) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [h.pos]
lemma vfb (h : Band p H L) (hg : Target L G) (hw : wc L j χ)
    (ha : p.vj H L j N a) (hr : |ω-j| ≤ 200000) :
    ‖localized χ G a ω‖ ≤ Real.exp (-(97/100)*L) := by
  have hb := (ha.bound ω hr (by simp)).trans
    (mul_le_mul_of_nonneg_right (xht h.xc hr) (Real.exp_pos _).le)
  rw [localized,norm_mul,norm_mul]
  calc
    _ ≤ ‖G ω‖ * (cost ω * Real.exp (L/100) * Real.exp (L/100)) :=
      mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hw.real ω)) hb (norm_nonneg _)
        (norm_nonneg _)
    _ = cost ω * ‖G ω‖ * (Real.exp (L/100) * Real.exp (L/100)) := by ring
    _ ≤ Real.exp (-L) * (Real.exp (L/100) * Real.exp (L/100)) :=
      mul_le_mul_of_nonneg_right (hg.real ω) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]
theorem zfd (h : Band p H L) (hg : Target L G) (hw : wc L j χ)
    (ha : p.vj H L j N a) :
    zg L j (localized χ G a) := by
  refine ⟨hw.center, fun z hr hi => ?_, fun z hr hi => ?_, fun z hr hi he => ?_,
    fun _ hr => vfb h hg hw ha hr⟩
  · exact ((hw.zs z).mul (hg.zho z hi).1).mul (ha.zs z hr hi)
  · rw [localized,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul (hw.rect z hi) (hg.zho z hi).2 (norm_nonneg _)
      (by positivity)) (wbm h hw ha hr hi) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · rw [localized,norm_mul,norm_mul]
    refine (mul_le_mul (mul_le_mul (hw.edge z hi he) (hg.zho z hi).2 (norm_nonneg _)
      (by positivity)) (wbm h hw ha hr hi) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}
lemma xad (ω : ℝ) (u v : ℂ) :
    cost ω * ‖u*v‖ = ‖u‖ * (cost ω * ‖v‖) := by
  rw [norm_mul]
  ring
lemma zdw (t : Fin n → ℝ) (w : Fin n → ℂ) (ω : ℝ) :
    ‖∑ i, w i * Complex.exp (-I*t i*ω)‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.norm_exp]
lemma zcf (h : Band p H L)
    (ha : p.vj H L j N a)
    {F : ℂ → ℂ} (hf : zg L j F) :
    Fits p H L (part p L j N F)
      (Real.exp (L/1000)) (Real.exp (-(95/100)*L)) (Real.exp (-2900*L)) := by
  obtain ⟨n,t,w,hn,ht,hw,he⟩ := h.xgw j F hf
  refine ⟨n,fun _ => N,t,w,hn,fun _ => ⟨ha.level,ha.cap⟩,ht,hw,fun ω => ?_⟩
  rw [← Finset.sum_mul]
  by_cases hω : |ω| ≤ 4000000*L^2
  · have hp : part p L j N F ω = (if |ω-j| ≤ 200000 then F ω else 0) * p.score N ω := by
      simp only [part,hω,true_and,ite_mul,zero_mul]
    rw [hp,← sub_mul,xad]
    refine (mul_le_mul (he ω hω) (h.score N ha.level ha.cap ω)
      (mul_nonneg (xm ω).le (norm_nonneg _)) (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [h.pos]
  · have hp : part p L j N F ω = 0 := by simp [part,hω]
    rw [hp,zero_sub,norm_neg,xad]
    refine (mul_le_mul ((zdw t w ω).trans hw)
      (h.far N ha.level ha.cap ω (le_of_not_ge hω))
      (mul_nonneg (xm ω).le (norm_nonneg _)) (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G a χ : ℂ → ℂ}
variable {M : ℝ} {b : ℂ → ℂ}
lemma vhm (h : Band p H L) (hg : Target L G) (hw : wc L j χ)
    (he : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
      a z * p.score N z + b z * p.score M z = 1) (ω : ℝ) :
    cost ω * ‖χ ω * G ω -
      (part p L j N (localized χ G a) ω + part p L j M (localized χ G b) ω)‖ ≤
        Real.exp (-4000*L) := by
  by_cases hr : |ω| ≤ 4000000*L^2
  · by_cases hx : |ω-j| ≤ 200000
    · have hs := he ω hx (by simp)
      have ht : part p L j N (localized χ G a) ω + part p L j M (localized χ G b) ω =
          χ ω * G ω := by
        simp only [part,hr,hx,and_self,↓reduceIte,localized]
        rw [mul_assoc (χ ω * G ω),mul_assoc (χ ω * G ω),← mul_add,hs,mul_one]
      rw [ht,sub_self,norm_zero,mul_zero]
      exact (Real.exp_pos _).le
    · simp only [part,hx,and_false,↓reduceIte,add_zero,sub_zero,xad]
      have ht := hw.edge ω (by simp)
        (by rw [Complex.ofReal_re]; linarith [lt_of_not_ge hx])
      refine (mul_le_mul ht (hg.real ω) (mul_nonneg (xm ω).le (norm_nonneg _))
        (by positivity)).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]
  · simp only [part,hr,false_and,↓reduceIte,add_zero,sub_zero,xad]
    exact (mul_le_of_le_one_left (mul_nonneg (xm ω).le (norm_nonneg _))
      (hw.real ω)).trans (hg.far ω (by nlinarith [lt_of_not_ge hr,sq_nonneg L]))
lemma wbd {x y c : ℝ} (h : x + c ≤ y + 1) : c * Real.exp x ≤ Real.exp y := by
  have hu : c ≤ Real.exp (y-x) := by linarith [Real.add_one_le_exp (y-x)]
  exact (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,sub_add_cancel])
theorem wfp (h : Band p H L) (hg : Target L G) (hw : wc L j χ)
    (ha : p.vj H L j N a) (hb : p.vj H L j M b)
    (he : ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
      a z * p.score N z + b z * p.score M z = 1) :
    Fits p H L (fun ω => χ ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L)) := by
  have h₁ := zcf h ha (zfd h hg hw ha)
  have h₂ := zcf h hb (zfd h hg hw hb)
  have hu := (h₁.add h₂).vai (vhm h hg hw he)
  refine hu.mono le_rfl (wbd (by linarith [h.xc]))
    (wbd (by linarith [h.xc])) ?_
  have ht : Real.exp (-4000*L) ≤ Real.exp (-2900*L) :=
    Real.exp_le_exp.mpr (by linarith [h.pos])
  exact (le_trans (by linarith : Real.exp (-4000*L) + 2*Real.exp (-2900*L) ≤
    3 * Real.exp (-2900*L)) (wbd (by linarith [h.xc])))
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Spectral
open Complex (I)
variable {m n : ℕ} {d H H' L j N A B E A' B' E' D ω : ℝ}
variable {p : Pattern m d} {f g : ℝ → ℂ}
variable {G : ℂ → ℂ} {χ : Fin n → ℂ → ℂ}
lemma zeh (hL : 1000000 ≤ L) (hg : Target L G)
    (hb : ∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1)
    (hc : ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L))
    (ω : ℝ) :
    cost ω * ‖G ω - ∑ i, χ i ω * G ω‖ ≤ Real.exp (-2400*L) := by
  rw [← Finset.sum_mul,← one_sub_mul,xad]
  rcases le_total |ω| (30000*L^2) with h|h
  · refine (mul_le_mul (hc ω h) (hg.real ω) (mul_nonneg (xm _).le (norm_nonneg _))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · have ht : ‖1 - ∑ i, χ i ω‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [hb ω]
    exact (mul_le_mul ht (hg.far ω h) (mul_nonneg (xm _).le (norm_nonneg _))
      (by norm_num)).trans (wbd (by linarith))
theorem wdz (h : Band p H L) (hg : Target L G)
    (hn : (n:ℝ) ≤ Real.exp (L/1000))
    (hb : ∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1)
    (hc : ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L))
    (hu : ∀ i, Fits p H L (fun ω => χ i ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L))) :
    Fits p H L (fun ω => G ω)
      (Real.exp (L/100)) (Real.exp (-(93/100)*L)) (Real.exp (-2200*L)) := by
  have ht := (Fits.sum (F:=fun i ω => χ i ω * G ω) hu).vai
    (zeh h.xc hg hb hc)
  refine ht.mono le_rfl ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h.pos]
  · have he : (n:ℝ) * Real.exp (-2500*L) ≤ Real.exp (-2400*L) := by
      refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [h.pos]
    exact (le_trans (by linarith : Real.exp (-2400*L) + n*Real.exp (-2500*L) ≤
      2 * Real.exp (-2400*L)) (wbd (by linarith [h.xc])))
theorem assemble {g : ℝ → ℝ} (h : Band p H L) (hg : Target L G)
    (hspec : ∀ ω : ℝ, G ω = spec g ω) (hH : H' ≤ H)
    (hinv : ∀ j : ℝ, |j| ≤ 61000*L^2 →
      ∃ N₁ N₂ : ℝ, ∃ a₁ a₂ : ℂ → ℂ,
      p.vj H L j N₁ a₁ ∧ p.vj H L j N₂ a₂ ∧
      ∀ z : ℂ, |z.re-j| ≤ 200000 → |z.im| ≤ 100000 →
        a₁ z * p.score N₁ z + a₂ z * p.score N₂ z = 1)
    (hw : ∃ n : ℕ, ∃ j : Fin n → ℝ, ∃ χ : Fin n → ℂ → ℂ,
      (n:ℝ) ≤ Real.exp (L/1000) ∧ (∀ i, wc L (j i) (χ i)) ∧
      (∀ ω : ℝ, ‖∑ i, χ i ω‖ ≤ 1) ∧
      ∀ ω : ℝ, |ω| ≤ 30000*L^2 → ‖1 - ∑ i, χ i ω‖ ≤ Real.exp (-3000*L)) :
    zbw p H' L g := by
  obtain ⟨n,j,χ,hn,hχ,hb,hc⟩ := hw
  have hu (i : Fin n) : Fits p H L (fun ω => χ i ω * G ω)
      (Real.exp (L/500)) (Real.exp (-(94/100)*L)) (Real.exp (-2500*L)) := by
    obtain ⟨N,M,a,b,ha,hb',he⟩ := hinv _ (hχ i).center
    exact wfp h hg (hχ i) ha hb' he
  have ht := (wdz h hg hn hb hc hu).mono hH le_rfl le_rfl le_rfl
  rw [show (fun ω : ℝ => G ω) = spec g from funext hspec] at ht
  exact ht
end Spectral
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Pattern
open Spectral
theorem wfs {d : ℝ} (p : Pattern 1000000 d)
    (hloc : ∀ᶠ L : ℝ in atTop, wbj L)
    (ha : ∀ᶠ N : ℝ in atTop, ∀ ζ : ℂ, |ζ.im| ≤ 250000 → AnalyticAt ℂ (p.score N) ζ)
    (hs : ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000)))
    (hg : ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk 1000000 L P Q →
      ∃ G : ℂ → ℂ, (∀ ω : ℝ, G ω = spec (P.xb-Q.xb) ω) ∧
        (∀ ζ : ℂ, |ζ.im| ≤ 100000 → AnalyticAt ℂ G ζ ∧ ‖G ζ‖ ≤ Real.exp (100*L)) ∧
        (∀ ω : ℝ, 30000*L^2 ≤ |ω| → cost ω * ‖G ω‖ ≤ Real.exp (-4000*L)))
    (ht : ∃ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, H ≤ N → N ≤ 500*L →
      ∀ ω : ℝ, 4000000*L^2 ≤ |ω| → cost ω * ‖p.score N ω‖ ≤ Real.exp (-4000*L))
    (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk 1000000 L P Q →
      Small (P.xb-Q.xb) (Real.exp (-L)) →
      zbw p H L (P.xb-Q.xb) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hs
  obtain ⟨B,hB⟩ := ht
  let R := max H (max A B)
  have hH : H ≤ R := le_max_left _ _
  have hR : max A B ≤ R := le_max_right _ _
  filter_upwards [hloc,hg,hB,zdc,eventually_ge_atTop (1000000:ℝ),
    p.zfo (by norm_num) ha R] with L h₀ h₁ h₂ hw hL hi
  intro P Q hp hsmall
  obtain ⟨G,hG,hstrip,hfar⟩ := h₁ P Q hp
  have hb : Band p R L := by
    refine ⟨hL,h₀,?_,fun N hn => h₂ N ((le_max_right A B).trans (hR.trans hn))⟩
    intro N hn hcap ω
    have hN := hA N ((le_max_left A B).trans (hR.trans hn))
    exact (hN.bound ω).trans (Real.exp_le_exp.mpr (by linarith))
  have htarget : Target L G := by
    refine ⟨hstrip,fun ω => ?_,hfar⟩
    rw [hG]
    exact hsmall.bound ω
  exact assemble hb htarget hG hH hi hw
end Pattern
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
def affine (c a x : ℝ) := c + a*x
lemma wbh (ha : 0 < a) (c x : ℝ) : (affine c a x - c) / a = x := by
  unfold affine
  field_simp
  ring
lemma xcm (ha : 0 < a) (c x : ℝ) : affine c a ((x-c)/a) = x := by
  unfold affine
  field_simp
  ring
lemma zaz (ha : 0 < a) (c : ℝ) : Function.Injective (affine c a) :=
  Function.LeftInverse.injective (g := fun x => (x-c)/a) (wbh ha c)
def xk (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) : za where
  S := P.S.image (affine c a)
  w := fun x => u * P.w ((x-c)/a)
  nonempty := P.nonempty.image _
  pos := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [wbh ha]
    exact mul_pos hu (P.pos z hz)
  off := by
    intro x hx
    rw [P.off ((x-c)/a) (fun h => hx (Finset.mem_image.mpr
      ⟨(x-c)/a,h,xcm ha c x⟩)),mul_zero]
lemma vbe (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (xk P c ha hu).S = P.S.image (affine c a) := rfl
lemma xax (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (x : ℝ) :
    (xk P c ha hu).w (affine c a x) = u * P.w x := by
  simp only [xk,wbh ha]
lemma zer (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (xk P c ha hu).total = u * P.total := by
  rw [za.total,za.total,vbe,Finset.sum_image (zaz ha c).injOn,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => xax P c ha hu x)
lemma vdq (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (k : ℕ) :
    (xk P c ha hu).moment k =
      ∑ j ∈ Finset.range (k+1), u * a^j * c^(k-j) * (k.choose j : ℝ) * P.moment j := by
  rw [za.moment,vbe,Finset.sum_image (zaz ha c).injOn]
  simp only [xax]
  simp only [show ∀ x, affine c a x = a*x+c from fun _ => add_comm _ _,
    add_pow,mul_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [za.moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma zds (h : ∀ x ∈ P.S, |x-0| ≤ d) (c : ℝ)
    (ha : 0 < a) (hu : 0 < u) :
    ∀ x ∈ (xk P c ha hu).S, |x-c| ≤ a*d := by
  intro x hx
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
  rw [affine,add_sub_cancel_left,abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (by simpa using h x hx') ha.le
lemma zcy (h : P.we Q 0 d m) (c : ℝ)
    (ha : 0 < a) (hu : 0 < u) :
    (xk P c ha hu).we (xk Q c ha hu) c (a*d) m := by
  refine ⟨zds h.left c ha hu,zds h.right c ha hu,?_⟩
  intro k hk
  rw [vdq,vdq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.vba j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hk)]
lemma vch (h : P.zh 1) (c : ℝ) (ha : 0 < a) (hu : 0 < u) :
    (xk P c ha hu).zh a := by
  intro x hx y hy hne
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
  have hxy : x ≠ y := fun e => hne (congrArg _ e)
  rw [affine,affine,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha]
  exact le_mul_of_one_le_right ha.le (h x hx' y hy' hxy)
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
lemma zdt {S : Finset ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (hg : ∀ x ∈ S, g (affine c a x) = u*f x) (r : ℝ) :
    xv (S.image (affine c a)) g (affine c a r) = u*a^2 * xv S f r := by
  rw [xv,xv,Finset.sum_image (zaz ha c).injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x hx,affine,affine]
  ring
lemma vfp {S : Finset ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hu : 0 < u)
    (hf : ∀ x ∈ S, 0 < f x) (hg : ∀ x ∈ S, g (affine c a x) = u*f x) :
    energy (S.image (affine c a)) g = u*a^2 * energy S f := by
  let T := S.image (affine c a)
  have hp (x : ℝ) (hx : x ∈ T) : 0 < g x := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [hg z hz]
    exact mul_pos hu (hf _ hz)
  refine le_antisymm ((vbq hp _).trans_eq (zdt ha hg (MMSE.center S f))) ?_
  let r := (MMSE.center T g - c)/a
  refine (mul_le_mul_of_nonneg_left (vbq hf r) (by positivity : 0 ≤ u*a^2)).trans_eq ?_
  rw [← zdt ha hg, show affine c a r = MMSE.center T g from xcm ha c _]
  rfl
lemma vgu (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u)
    (hs : 0 < s) (t x : ℝ) :
    wt (xk P c ha hu).w s (√s*c+t) (affine c a x) =
      u * wt P.w (s*a^2) t x := by
  rw [wt,wt,xax,K_eq,K_eq,Real.sqrt_mul hs.le, Real.sqrt_sq ha.le,
    affine,show √s*c+t-√s*(c+a*x) = t-√s*a*x by ring]
  ring
lemma wer (P : za) (c : ℝ) (ha : 0 < a) (hu : 0 < u) (hs : 0 < s) :
    (xk P c ha hu).value s = u*a^2 * P.value (s*a^2) := by
  rw [za.value,za.value,vdj,vdj,
    ← integral_add_left_eq_self (vn (xk P c ha hu).S
      (xk P c ha hu).w s) (√s*c),← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun t => ?_
  dsimp only
  rw [vn,vn,vbe]
  exact vfp ha hu (xbf P.pos _ _) (fun x _ => vgu P c ha hu hs t x)
def xbh (y : ℝ) := Real.exp (-y/2)
lemma zbf (y : ℝ) : 0 < xbh y := Real.exp_pos _
lemma vcy (P : za) (c y : ℝ) (hu : 0 < u) (x : ℝ) :
    (xk P c (zbf y) hu).xb x = u * P.xb (x-y) := by
  have hs : Real.exp x * xbh y ^ 2 = Real.exp (x-y) := by
    rw [xbh,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [za.xb,wer _ _ _ _ (Real.exp_pos _),za.xb,hs,← hs]
  ring
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Assembly
open Complex (I)
variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}
open Placement
def mass (p : Pattern m d) (N : ℝ) := 1 + tiny p.base N
lemma zgb (p : Pattern m d) (N : ℝ) : 1 ≤ mass p N :=
  le_add_of_nonneg_right (p.xd N).le
lemma wal (p : Pattern m d) (N : ℝ) : 0 < mass p N :=
  one_pos.trans_le (zgb p N)
def normalized (p : Pattern m d) (N : ℝ) (P : za) :=
  xk P 0 one_pos (inv_pos.mpr (wal p N))
def first (p : Pattern m d) (N : ℝ) := normalized p N (p.left N)
def second (p : Pattern m d) (N : ℝ) := normalized p N (p.right N)
def wq (p : Pattern m d) (N : ℝ) (w : ℂ) := -w.re * mass p N
lemma vbm (p : Pattern m d) (N : ℝ) (P : za) (x : ℝ) :
    (normalized p N P).xb x = (mass p N)⁻¹ * P.xb x := by
  rw [normalized,za.xb,wer _ _ _ _ (Real.exp_pos _),za.xb]
  ring_nf
lemma wcw (p : Pattern m d) (N x : ℝ) (w : ℂ) :
    wq p N w * ((first p N).xb x - (second p N).xb x) =
      -w.re * p.diff N x := by
  rw [wq,first,second,vbm,vbm,Pattern.diff,
    ← mul_sub,← mul_assoc,mul_assoc (-w.re),mul_inv_cancel₀ (wal p N).ne',mul_one]
lemma vdm (p : Pattern m d) (N : ℝ) (w : ℂ) :
    |w.re| ≤ |wq p N w| := by
  rw [wq,abs_mul,abs_neg,abs_of_pos (wal p N)]
  exact le_mul_of_one_le_right (abs_nonneg _) (zgb p N)
lemma xdn (h : mass p N ≤ 2) (w : ℂ) :
    |wq p N w| ≤ 2*‖w‖ := by
  rw [wq,abs_mul,abs_neg,abs_of_pos (wal p N),mul_comm]
  exact mul_le_mul h (Complex.abs_re_le_norm w) (abs_nonneg _) (by norm_num)
variable {P : za} {C : ℝ}
lemma vda (h : P.total = mass p N) : (normalized p N P).total = 1 := by
  rw [normalized,zer,h,inv_mul_cancel₀ (wal p N).ne']
lemma vbx (hL : 1 ≤ L) (hc : C ≤ 999*L) (h : P.wa C)
    (hm : P.total = mass p N) : (normalized p N P).wa (1000*L) := by
  refine ⟨by rw [vda hm]; norm_num,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  rw [normalized,xax,le_inv_mul_iff₀ (wal p N)]
  have h₁ : mass p N ≤ Real.exp L := by
    rw [← hm]
    linarith only [h.total_le,hL,Real.add_one_le_exp L]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans (le_trans ?_ (h.floor _ hu))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hc]
lemma zfs (p : Pattern m d) :
    ∀ᶠ N : ℝ in atTop, mass p N ≤ 2 ∧
      ∀ L : ℝ, 1 ≤ L → N ≤ 500*L → zbt m d L (first p N) (second p N) := by
  obtain ⟨C,hC,_,hr⟩ := p.regular
  filter_upwards [hr,p.change,eventually_ge_atTop (2*C)] with N h he hn
  obtain ⟨hl,hr,hsl,hsr,_⟩ := h
  obtain ⟨_,_,_,_,hml,hmr,hmatch⟩ := he
  change (p.left N).total = mass p N at hml
  change (p.right N).total = mass p N at hmr
  refine ⟨hml ▸ hl.total_le,fun L hL hN => ?_⟩
  refine ⟨vda hml,vda hmr,
    vbx hL (by linarith only [hL,hN,hn]) hl hml,
    vbx hL (by linarith only [hL,hN,hn]) hr hmr,
    vch hsl 0 one_pos (inv_pos.mpr (wal p N)),
    vch hsr 0 one_pos (inv_pos.mpr (wal p N)),?_⟩
  have h := zcy hmatch 0 one_pos (inv_pos.mpr (wal p N)); simp only [one_mul] at h; exact h
end Assembly
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Assembly
open Complex (I)
variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}
open scoped ComplexConjugate
def phase (y ω : ℝ) : ℂ := Complex.exp (-I*y*ω)
lemma xhp (y ω : ℝ) : ‖phase y ω‖ = 1 := by simp [phase,Complex.norm_exp]
lemma vfo (y ω : ℝ) : conj (phase y (-ω)) = phase y ω := by
  simp only [phase,← Complex.exp_conj,map_mul,map_neg,Complex.ofReal_neg,Complex.conj_I,
    Complex.conj_ofReal]
  ring_nf
lemma reflect (f : ℝ → ℝ) (ω : ℝ) : conj (spec f (-ω)) = spec f ω := by
  erw [spec,spec,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.ofReal_neg,
    Complex.conj_I,Complex.conj_ofReal]
  ring_nf
lemma zej (p : Pattern m d) (N ω : ℝ) :
    conj (p.score N ((-ω:ℝ):ℂ)) = p.score N ω := reflect (p.diff N) ω
lemma xew (f : ℝ → ℝ) (y ω : ℝ) :
    spec (fun x => f (x-y)) ω = phase y ω * spec f ω := by
  erw [spec,← integral_add_right_eq_self (fun x : ℝ =>
    Complex.exp (-I * ω * x) * (f (x-y):ℂ)) y,spec,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [add_sub_cancel_right,phase,← mul_assoc,← Complex.exp_add,Complex.ofReal_add]
  ring_nf
lemma whg (f : ℝ → ℝ) (r ω : ℝ) :
    spec (fun x => r*f x) ω = r*spec f ω := by
  simp only [spec,Complex.ofReal_mul]
  erw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring
lemma xih (S : Finset (Fin n)) (g : Fin n → ℝ → ℝ) (hg : ∀ i, Integrable (g i)) (ω : ℝ) :
    spec (fun x => ∑ i ∈ S, g i x) ω = ∑ i ∈ S, spec (g i) ω := by
  simp only [spec,Complex.ofReal_sum,Finset.mul_sum]
  exact integral_finset_sum S fun i _ => wec (hg i) ω
variable (p) (N t : Fin n → ℝ) (w : Fin n → ℂ)
def vs (p : Pattern m d) (N t : Fin n → ℝ) (w : Fin n → ℂ)
    (S : Finset (Fin n)) (ω : ℝ) :=
  ∑ i ∈ S, (w i * phase (t i) ω) * p.score (N i) ω
def realPart (w : Fin n → ℂ) (i : Fin n) := ((w i).re:ℂ)
lemma symmetrize (f : ℝ → ℝ) (S : Finset (Fin n)) (ω : ℝ) :
    spec f ω - vs p N t (realPart w) S ω =
      ((spec f ω - vs p N t w S ω) + conj (spec f (-ω) - vs p N t w S (-ω)))/2 := by
  have h : vs p N t w S ω + conj (vs p N t w S (-ω)) =
      2 * vs p N t (realPart w) S ω := by
    simp only [vs,map_sum,map_mul,vfo,zej,← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul,← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,realPart]
    ring
  rw [map_sub,reflect]
  linear_combination h/2
lemma zel (f : ℝ → ℝ) (S : Finset (Fin n)) (b : ℝ)
    (h : ∀ ω, cost ω * ‖spec f ω - vs p N t w S ω‖ ≤ b) (ω : ℝ) :
    cost ω * ‖spec f ω - vs p N t (realPart w) S ω‖ ≤ b := by
  rw [symmetrize,norm_div,Complex.norm_ofNat,mul_div_assoc',div_le_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (xm ω).le).trans ?_
  have hn := h (-ω)
  rw [show cost (-ω) = cost ω by simp [cost]] at hn
  rw [mul_add,Complex.norm_conj]
  linarith only [h ω,hn]
def xek (p : Pattern m d) (N t : Fin n → ℝ) (w : Fin n → ℂ)
    (S : Finset (Fin n)) (x : ℝ) :=
  ∑ i ∈ S, -(w i).re * p.diff (N i) (x-t i)
variable {p N t w}
lemma xfn (h : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (t : Fin n → ℝ) (w : Fin n → ℂ) (S : Finset (Fin n)) :
    Continuous (xek p N t w S) ∧ Integrable (xek p N t w S) ∧
    ∀ ω : ℝ, spec (xek p N t w S) ω = -vs p N t (realPart w) S ω := by
  let g (i : Fin n) (x : ℝ) := -(w i).re * p.diff (N i) (x-t i)
  have hi (i : Fin n) : Integrable (g i) :=
    ((h i).int.comp_sub_right (t i)).const_mul _
  refine ⟨continuous_finset_sum S (fun i _ => continuous_const.mul
    ((h i).cont.comp (continuous_id'.sub continuous_const))),
    integrable_finset_sum S (fun i _ => hi i),fun ω => ?_⟩
  change spec (fun x => ∑ i ∈ S, g i x) ω = _
  rw [xih S g hi,vs,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [whg,xew,Complex.ofReal_neg,neg_mul,← mul_assoc,realPart]
  rfl
end Assembly
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Assembly
open Complex (I)
variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}
def kept (L : ℝ) (w : Fin n → ℂ) := Finset.univ.filter fun i => Real.exp (-2000*L) ≤ |(w i).re|
lemma count_le (S : Finset (Fin n)) : (S.card:ℝ) ≤ n := by
  exact_mod_cast (show S.card ≤ n by simpa using S.card_le_univ)
variable {N t : Fin n → ℝ} {w : Fin n → ℂ}
lemma xhl {i : Fin n} (hi : i ∈ kept L w) :
    Real.exp (-2000*L) ≤ |(w i).re| := (Finset.mem_filter.mp hi).2
lemma xfu {i : Fin n} (hi : i ∈ (kept L w)ᶜ) :
    |(w i).re| ≤ Real.exp (-2000*L) := by
  exact le_of_not_ge fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
lemma zhu (hL : 1 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, N i ≤ 500*L)
    (hs : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (t : Fin n → ℝ) (w : Fin n → ℂ) (ω : ℝ) :
    cost ω * ‖vs p N t (realPart w) (kept L w)ᶜ ω‖ ≤ Real.exp (-1999*L) := by
  let S := (kept L w)ᶜ
  have hb := (count_le S).trans hn
  unfold vs
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (xm ω).le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=fun _ => Real.exp (-2000*L)*Real.exp (L/100))
    (fun i hi => ?_)).trans ?_
  · rw [norm_mul,norm_mul,xhp,mul_one,realPart,Complex.norm_real,Real.norm_eq_abs,
      mul_left_comm]
    have he : cost ω * ‖p.score (N i) ω‖ ≤ Real.exp (L/100) :=
      (hs i).bound ω |>.trans (Real.exp_le_exp.mpr (by linarith only [hN i]))
    exact mul_le_mul (xfu hi) he (mul_nonneg (xm ω).le (norm_nonneg _))
      (Real.exp_pos _).le
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hL]
lemma xef (hL : 1 ≤ L) :
    Real.exp (-2200*L) + Real.exp (-1999*L) ≤ Real.exp (-1500*L) := by
  have h₀ : Real.exp (-2200*L) ≤ Real.exp (-1999*L) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have h₁ : 2 ≤ Real.exp (499*L) := by linarith only [Real.add_one_le_exp (499*L),hL]
  refine le_trans (b:=2*Real.exp (-1999*L)) (by linarith only [h₀]) ?_
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
lemma zhr (hL : 1 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, N i ≤ 500*L)
    (hs : ∀ i, Small (p.diff (N i)) (Real.exp (N i/50000)))
    (hf : Small f (Real.exp (-L)))
    (ha : ∀ ω : ℝ, cost ω * ‖spec f ω - vs p N t w Finset.univ ω‖ ≤ Real.exp (-2200*L)) :
    Small (f + xek p N t w (kept L w)) (Real.exp (-1500*L)) := by
  obtain ⟨hc,hi,he⟩ := xfn hs t w (kept L w)
  refine ⟨hf.cont.add hc,hf.int.add hi,fun ω => ?_⟩
  have hx : vs p N t (realPart w) (kept L w) ω +
      vs p N t (realPart w) (kept L w)ᶜ ω =
      vs p N t (realPart w) Finset.univ ω :=
    Finset.sum_add_sum_compl _ _
  have hh := zel p N t w f Finset.univ _ ha ω
  rw [zge hf.int hi,he,show spec f ω + -vs p N t (realPart w) (kept L w) ω =
    (spec f ω - vs p N t (realPart w) Finset.univ ω) +
    vs p N t (realPart w) (kept L w)ᶜ ω by rw [← hx]; ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (xm ω).le).trans ?_
  rw [mul_add]
  exact (add_le_add hh (zhu hL hn hN hs t w ω)).trans (xef hL)
end Assembly
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Assembly
open Complex (I)
variable {m n : ℕ} {d H L N x y r ω : ℝ} {p : Pattern m d} {f : ℝ → ℝ}
def index (S : Finset (Fin n)) (i : Fin S.card) : Fin n := S.equivFin.symm i
lemma whv (S : Finset (Fin n)) (i : Fin S.card) : index S i ∈ S :=
  (S.equivFin.symm i).property
lemma xfi (S : Finset (Fin n)) (g : Fin n → ℝ) :
    ∑ i, g (index S i) = ∑ i ∈ S, g i := by
  refine (S.equivFin.symm.sum_comp (fun i => g i.val)).trans ?_
  rw [Finset.univ_eq_attach,Finset.sum_attach]
lemma wck (hL : 100 ≤ L) :
    2 * Real.exp (-(93/100)*L) ≤ Real.exp (-9*L/10) := by
  have h : 2 ≤ Real.exp (3*L/100) := by linarith only [Real.add_one_le_exp (3*L/100),hL]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
variable {N t : Fin n → ℝ} {w : Fin n → ℂ}
lemma veo (hL : 100 ≤ L) (hN : ∀ i, mass p (N i) ≤ 2)
    (hw : (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L)) (S : Finset (Fin n)) :
    (∑ i ∈ S, |wq p (N i) (w i)|) ≤ Real.exp (-9*L/10) := by
  refine (Finset.sum_le_sum (fun i _ => xdn (hN i) (w i))).trans ?_
  rw [← Finset.mul_sum]
  have h : (∑ i ∈ S, ‖w i‖) ≤ Real.exp (-(93/100)*L) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => norm_nonneg _)).trans hw
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans (wck hL)
lemma realize (hL : 100 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    (hN : ∀ i, mass p (N i) ≤ 2)
    (hP : ∀ i, zbt m d L (first p (N i)) (second p (N i)))
    (ht : ∀ i, |t i| ≤ L/10)
    (hw : (∑ i, ‖w i‖) ≤ Real.exp (-(93/100)*L)) :
    ∃ (k : ℕ) (A B : Fin k → za) (a y : Fin k → ℝ), Batch m d L A B a y ∧
      wai A B a y = xek p N t w (kept L w) := by
  let S := kept L w
  let A (i : Fin S.card) := first p (N (index S i))
  let B (i : Fin S.card) := second p (N (index S i))
  let a (i : Fin S.card) := wq p (N (index S i)) (w (index S i))
  let y (i : Fin S.card) := t (index S i)
  refine ⟨_,A,B,a,y,⟨(count_le S).trans hn,?_,?_,fun i => ht _,fun i => hP _⟩,?_⟩
  · exact (xfi S (fun i => |wq p (N i) (w i)|)).trans_le
      (veo hL hN hw S)
  · intro i
    exact (xhl (whv S i)).trans (vdm _ _ _)
  funext x
  simp only [wai,A,B,a,y,wcw]
  exact xfi S (fun i => -(w i).re * p.diff (N i) (x-t i))
end Assembly
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Assembly
theorem wcm {m : ℕ} {d : ℝ} (p : Pattern m d)
    (ha : ∀ H : ℝ, ∀ᶠ L : ℝ in atTop, ∀ P Q : za, wk m L P Q →
      Small (P.xb-Q.xb) (Real.exp (-L)) → zbw p H L (P.xb-Q.xb))
    (hb : ∀ᶠ N : ℝ in atTop, Small (p.diff N) (Real.exp (N/50000))) :
    wcf Small m d := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((zfs p).and hb)
  filter_upwards [ha H,eventually_ge_atTop (100:ℝ)] with L h hL P Q hp hf
  obtain ⟨n,N,t,w,hn,hN,ht,hw,he⟩ := h P Q hp hf
  have hL' : 1 ≤ L := by linarith only [hL]
  have hh (i : Fin n) := hH (N i) (hN i).1
  have hm (i : Fin n) := (hh i).1.1
  have hP (i : Fin n) := (hh i).1.2 L hL' (hN i).2
  have hs (i : Fin n) := (hh i).2
  obtain ⟨k,A,B,a,y,hB,hY⟩ := realize hL hn hm hP ht hw
  refine ⟨k,A,B,a,y,hB,?_⟩
  rw [hY]
  exact zhr hL' hn (fun i => (hN i).2) hs hf he
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace LatticeCloud
variable {P Q : za} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}
def node (j : ℕ) : ℝ := -1 + j
def nodes (m : ℕ) : Finset ℝ := (Finset.range (m+1)).image node
lemma zgp : Function.Injective node := by
  intro j k h
  exact Nat.cast_injective (R:=ℝ) (add_left_cancel h)
lemma xba (hj : j ≤ m) : node j ∈ nodes m :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩
lemma wcb (h : x ∈ nodes m) : ∃ j ≤ m, node j = x := by
  obtain ⟨j,hj,hh⟩ := Finset.mem_image.mp h
  exact ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),hh⟩
lemma xhi (m : ℕ) : (nodes m).card = m+1 := by
  rw [nodes, Finset.card_image_of_injective _ zgp,Finset.card_range]
lemma vho (hm : 1 ≤ m) : 0 ∈ nodes m := by
  simpa [node] using xba hm
lemma xhx (hm : 2 ≤ m) : 1 ∈ nodes m := by
  have h := xba hm
  norm_num [node] at h
  exact h
lemma vfg (m : ℕ) : -1 ∈ nodes m := by
  simpa [node] using xba (Nat.zero_le m)
lemma vaw (hx : x ∈ nodes m) : |x| ≤ (m:ℝ)+1 := by
  obtain ⟨j,hj,rfl⟩ := wcb hx
  have h : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast hj
  rw [node,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
lemma zfk (hx : x ∈ nodes m) (hy : y ∈ nodes m) (hne : x ≠ y) :
    1 ≤ |x-y| := by
  obtain ⟨j,_,rfl⟩ := wcb hx
  obtain ⟨k,_,rfl⟩ := wcb hy
  have hj : j ≠ k := fun h => hne (congrArg node h)
  rw [node,node]
  rcases lt_or_gt_of_ne hj with h|h
  · have h' : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    linarith [neg_le_abs ((-1+j:ℝ)-(-1+k))]
  have h' : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  linarith [le_abs_self ((-1+j:ℝ)-(-1+k))]
def delta (m : ℕ) (x : ℝ) : ℝ :=
  if x ∈ nodes m then (-1:ℝ)^(m - ⌊x+1⌋₊) * m.choose ⌊x+1⌋₊ else 0
lemma zdz (hj : j ≤ m) :
    delta m (node j) = (-1:ℝ)^(m-j) * m.choose j := by
  rw [delta, if_pos (xba hj), show node j + 1 = (j:ℝ) by unfold node; ring,
    Nat.floor_natCast]
lemma whh (m : ℕ) : delta m (node m) = 1 := by
  simp [zdz (le_refl m)]
lemma wih (hm : 1 ≤ m) : delta m 0 ≠ 0 := by
  have h := zdz hm
  simp [node] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) (by exact_mod_cast (by omega : m ≠ 0))
lemma zgl (hk : k < m) : ∑ x ∈ nodes m, delta m x * x^k = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ) hk) (-1)
  rw [fwdDiff_iter_eq_sum_shift,Pi.zero_apply] at h
  rw [nodes,Finset.sum_image zgp.injOn,← h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [zdz (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simp [zsmul_eq_mul,node]
lemma zdh (h : P.S ⊆ nodes m) (k : ℕ) :
    P.moment k = ∑ x ∈ nodes m, P.w x * x^k := by
  refine Finset.sum_subset h fun x _ hx => ?_
  rw [P.off x hx,zero_mul]
lemma vct (hP : P.S ⊆ nodes m) (hQ : Q.S ⊆ nodes m)
    (h : ∀ x, P.w x - Q.w x = τ * delta m x) : P.we Q 0 (m+1) m := by
  refine ⟨fun x hx => by rw [sub_zero]; exact vaw (hP hx),
    fun x hx => by rw [sub_zero]; exact vaw (hQ hx),fun k hk => ?_⟩
  rw [zdh hP,zdh hQ,← sub_eq_zero,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul,h,mul_assoc]
  rw [← Finset.mul_sum,zgl hk,mul_zero]
lemma xcs (hm : 1 ≤ m) (h : P.we Q 0 d m) : P.total = Q.total := by
  simpa [za.total,za.moment] using h.vba 0 hm
end LatticeCloud
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace LatticeCloud
variable {P Q : za} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}
def vez (P : za) (v : ℝ → ℝ) : Prop := ∀ x, x ∉ P.S → v x = 0
def waa (P : za) (v : ℝ → ℝ) : ℝ := 1 + ∑ x ∈ P.S, |v x|
lemma zfp (P : za) (v : ℝ → ℝ) : 0 < waa P v :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
lemma vfy (v : ℝ → ℝ) (hx : x ∈ P.S) : |v x| ≤ waa P v := by
  refine le_trans (Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) hx) ?_
  exact le_add_of_nonneg_left zero_le_one
lemma xgk (P : za) (v : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/8 ∧ τ * waa P v ≤ a ∧ τ * waa P v ≤ b := by
  have hm := zfp P v
  let τ := min (1/8) (min a b / waa P v)
  have ht : τ * waa P v ≤ min a b := (le_div_iff₀ hm).mp (min_le_right _ _)
  exact ⟨τ,by unfold τ; positivity,min_le_left _ _,ht.trans (min_le_left _ _),
    ht.trans (min_le_right _ _)⟩
def vai (P : za) (v : ℝ → ℝ) (τ : ℝ) : za := by
  classical
  exact if h : ∀ x ∈ P.S, 0 < P.w x + τ*v x then
    ⟨P.S,fun x => if x ∈ P.S then P.w x + τ*v x else 0,P.nonempty,
      fun x hx => by simpa only [if_pos hx] using h x hx, fun _ hx => if_neg hx⟩
  else P
lemma zar (P : za) (v : ℝ → ℝ) (τ : ℝ) : (vai P v τ).S = P.S := by
  unfold vai
  split <;> rfl
structure vew (P : za) (v : ℝ → ℝ) (τ a : ℝ) : Prop where
  weight : ∀ x, (vai P v τ).w x = P.w x + τ*v x
  floor : ∀ x ∈ P.S, a/2 ≤ (vai P v τ).w x
  variation : (vai P v τ).variation P ≤ τ * waa P v
lemma whe (hv : vez P v) (ha : 0 < a) (hf : ∀ x ∈ P.S, a ≤ P.w x)
    (ht : 0 < τ) (hs : τ * waa P v ≤ a/2) : vew P v τ a := by
  have hl (x : ℝ) (hx : x ∈ P.S) : a/2 ≤ P.w x + τ*v x := by
    have hu : |τ*v x| ≤ a/2 := by
      rw [abs_mul,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (vfy v hx) ht.le).trans hs
    linarith only [(abs_le.mp hu).1,hf x hx]
  have h (x : ℝ) (hx : x ∈ P.S) : 0 < P.w x + τ*v x :=
    lt_of_lt_of_le (half_pos ha) (hl x hx)
  have hw (x : ℝ) : (vai P v τ).w x = P.w x + τ*v x := by
    by_cases hx : x ∈ P.S
    · rw [vai,dif_pos h]
      exact if_pos hx
    rw [(vai P v τ).off x (by rwa [zar]),P.off x hx,hv x hx,mul_zero,add_zero]
  refine ⟨hw,fun x hx => (hl x hx).trans_eq (hw x).symm,?_⟩
  rw [za.variation,zar,Finset.union_idempotent]
  simp_rw [hw,add_sub_cancel_left,abs_mul,abs_of_pos ht]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.le
end LatticeCloud
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace CloudLimit
variable {P Q : ℕ → za} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}
structure Bounds (P : ℕ → za) (C : ℝ) : Prop where
  wiy : ∀ n, (P n).wab (P (n+1))
  mass : ∀ n, (P n).total ≤ C
  square : ∀ n, (P n).moment 2 ≤ C
def weight (P : ℕ → za) (x : ℝ) := ⨆ n, (P n).w x
def total (P : ℕ → za) := ∑' x, weight P x
lemma zah (A : za) (x : ℝ) : 0 ≤ A.w x := by
  by_cases h : x ∈ A.S
  · exact (A.pos x h).le
  exact (A.off x h).symm.le
lemma xdr (A : za) (x : ℝ) : A.w x ≤ A.total := by
  by_cases h : x ∈ A.S
  · exact Finset.single_le_sum (f := A.w) (fun i _ => zah A i) h
  rw [A.off x h]
  exact Finset.sum_nonneg (fun i _ => zah A i)
lemma Bounds.bdd (h : Bounds P C) (x : ℝ) :
    BddAbove (range fun n => (P n).w x) := by
  refine ⟨C,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (xdr (P n) x).trans (h.mass n)
lemma Bounds.le (h : Bounds P C) (n : ℕ) (x : ℝ) : (P n).w x ≤ weight P x :=
  le_ciSup (h.bdd x) n
lemma Bounds.nn (h : Bounds P C) (x : ℝ) : 0 ≤ weight P x :=
  (zah (P 0) x).trans (h.le 0 x)
lemma Bounds.point (h : Bounds P C) (x : ℝ) :
    Tendsto (fun n => (P n).w x) atTop (𝓝 (weight P x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => h.wiy n x)) (h.bdd x)
lemma xfs (A : za) (hf : ∀ x, 0 ≤ f x) (S : Finset ℝ) :
    ∑ x ∈ S, A.w x * f x ≤ ∑ x ∈ A.S, A.w x * f x := by
  have hs : HasSum (fun x => A.w x * f x) (∑ x ∈ A.S, A.w x * f x) :=
    hasSum_sum_of_ne_finset_zero (fun x hx => by rw [A.off x hx, zero_mul])
  exact (hs.summable.sum_le_tsum S
    (fun i _ => mul_nonneg (zah A i) (hf i))).trans_eq hs.tsum_eq
lemma Bounds.wb (h : Bounds P C) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ n, ∑ x ∈ (P n).S, (P n).w x * f x ≤ M) :
    Summable (fun x => weight P x * f x) := by
  apply summable_of_sum_le (c := M) (fun x => mul_nonneg (h.nn x) (hf x))
  intro S
  have ht : Tendsto (fun n => ∑ x ∈ S, (P n).w x * f x) atTop
      (𝓝 (∑ x ∈ S, weight P x * f x)) :=
    tendsto_finset_sum S (fun x _ => (h.point x).mul_const _)
  exact le_of_tendsto ht (Eventually.of_forall fun n => (xfs (P n) hf S).trans (hb n))
lemma Bounds.summable (h : Bounds P C) : Summable (weight P) := by
  simpa using h.wb (f := fun _ => 1) (M := C) (fun _ => zero_le_one)
    (by simpa [za.total] using h.mass)
lemma Bounds.xiv (h : Bounds P C) : Summable (fun x => weight P x * x^2) :=
  h.wb (fun x => sq_nonneg x) h.square
lemma Bounds.xbn (h : Bounds P C) : 0 < total P := by
  obtain ⟨x,hx⟩ := (P 0).nonempty
  exact h.summable.tsum_pos h.nn x (((P 0).pos x hx).trans_le (h.le 0 x))
lemma Bounds.vbt (h : Bounds P C)
    (hs : HasSum (fun x => β * weight P x * f x) M) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, (P n).w x * f x) atTop (𝓝 M) := by
  let F := fun n x => β * (P n).w x * f x
  have ht (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (β * weight P x * f x)) :=
    ((h.point x).const_mul β).mul_const _
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ ‖β * weight P x * f x‖ := by
    unfold F
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (zah (P n) x), Real.norm_of_nonneg (h.nn x)]
    gcongr
    exact h.le n x
  have ht' := tendsto_tsum_of_dominated_convergence hs.summable.norm ht
    (Eventually.of_forall hb)
  rw [hs.tsum_eq] at ht'
  refine ht'.congr' <| Eventually.of_forall fun n => ?_
  dsimp only
  rw [tsum_eq_sum (s := (P n).S) (fun x hx => by simp [F,(P n).off x hx]),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
lemma Bounds.xdt (h : Bounds P C) :
    Tendsto (fun n => (P n).total) atTop (𝓝 (total P)) := by
  simpa [za.total] using
    h.vbt (β := 1) (f := fun _ => 1) (M := total P)
      (by simpa [total] using h.summable.hasSum)
end CloudLimit
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
open CloudLimit
variable {ι : Type*} [Fintype ι] [Nonempty ι] {H J : ι → za}
omit [Nonempty ι] in
private lemma zfc (H : ι → za) (i : ι) (x : ℝ) :
    (H i).w x ≤ ∑ j, (H j).w x :=
  Finset.single_le_sum (f := fun j => (H j).w x)
    (fun _ _ => zah _ _) (Finset.mem_univ i)
def combine (H : ι → za) : za where
  S := Finset.univ.biUnion (fun i => (H i).S)
  w := fun x => ∑ i, (H i).w x
  nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x,hx⟩ := (H i).nonempty
    exact ⟨x,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩
  pos := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ((H i).pos x hi).trans_le (zfc H i x)
  off := by
    intro x hx
    exact Finset.sum_eq_zero (fun i hi => (H i).off x
      (fun h => hx (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)))
lemma zac (H : ι → za) :
    (combine H).xi Finset.univ H := fun _ => rfl
lemma waf {x : ℝ} : x ∈ (combine H).S ↔ ∃ i, x ∈ (H i).S := by
  simp [combine]
lemma xce (H : ι → za) (i : ι) : (H i).wab (combine H) :=
  zfc H i
lemma vdu (H : ι → za) (f : ℝ → ℝ) :
    (∑ x ∈ (combine H).S, (combine H).w x * f x) =
      ∑ i, ∑ x ∈ (H i).S, (H i).w x * f x := by
  simp only [zac H _,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  apply Finset.sum_subset (fun x hx => waf.mpr ⟨i,hx⟩)
  intro x _ hx
  rw [(H i).off x hx,zero_mul]
lemma zfq (H : ι → za) : (combine H).total = ∑ i, (H i).total := by
  simpa only [mul_one,za.total] using vdu H (fun _ => 1)
lemma zbj (H : ι → za) (k : ℕ) :
    (combine H).moment k = ∑ i, (H i).moment k := vdu H (fun x => x^k)
lemma wfw (a : ι → ℝ) (h : ∀ i, (H i).we (J i) (a i) d m)
    (k : ℕ) (hk : k < m) :
    (combine H).moment k = (combine J).moment k := by
  rw [zbj,zbj]
  exact Finset.sum_congr rfl (fun i _ => (h i).vba k hk)
lemma xbl (h : ∀ i, (H i).wa a) (ht : (combine H).total ≤ 2) :
    (combine H).wa a := by
  refine ⟨ht,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := waf.mp hx
  exact ((h i).floor x hi).trans (xce H i x)
def vaf (H : ι → za) (D : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ (H i).S, ∀ y ∈ (H j).S, D ≤ |x-y|
lemma xcj (h : ∀ i, (H i).zh a) (hd : a ≤ d) (hs : vaf H d) :
    (combine H).zh a := by
  intro x hx y hy hne
  obtain ⟨i,hi⟩ := waf.mp hx
  obtain ⟨j,hj⟩ := waf.mp hy
  by_cases he : i = j
  · subst j
    exact h i x hi y hj hne
  exact hd.trans (hs i j he x hi y hj)
lemma xex (hs : vaf H d) (hd : 0 < d) {i : ι} (hx : x ∈ (H i).S) :
    (combine H).w x = (H i).w x := by
  classical
  rw [zac H x]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji => ?_
  refine (H j).off x fun hj => ?_
  have hh := hs j i hji x hj x hx
  rw [sub_self,abs_zero] at hh
  exact hd.not_ge hh
lemma vhz (P : za) (h : ∀ x ∈ P.S, |x| ≤ d) :
    P.moment 2 ≤ P.total * d^2 := by
  rw [za.moment,za.total,Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (P.pos x hx).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (h x hx) 2
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
open Real
def radius (L : ℝ) := Real.exp (3*L/50)
def distance (L : ℝ) := Real.exp (L/4)
def zaa (L : ℝ) := Real.exp (-9*L/10)
def xp (L : ℝ) := Real.exp (-L/5)
def slot : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1
def site (L : ℝ) (j : Option (Fin n)) := 3 * (slot j : ℝ) * distance L
lemma zis (j : Option (Fin n)) : slot j ≤ n := by
  cases j with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt
lemma zij : Function.Injective (slot (n := n)) := by
  rintro (_|i) (_|j) <;> simp [slot]
  exact Fin.ext
lemma vil {i j : Option (Fin n)} (hij : i ≠ j) : 1 ≤ |(slot i:ℝ) - slot j| := by
  rcases lt_or_gt_of_ne (zij.ne hij) with h|h
  · have hp : (slot i : ℝ) + 1 ≤ slot j := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith : 1 ≤ -((slot i:ℝ)-slot j)) (neg_le_abs _)
  have hp : (slot j : ℝ) + 1 ≤ slot i := by exact_mod_cast Nat.succ_le_of_lt h
  exact le_trans (by linarith : 1 ≤ (slot i:ℝ)-slot j) (le_abs_self _)
lemma wgu (L : ℝ) {i j : Option (Fin n)} (hij : i ≠ j) :
    3 * distance L ≤ |site L i - site L j| := by
  have hd : 0 < distance L := Real.exp_pos _
  rw [show site L i - site L j = 3 * distance L * ((slot i : ℝ)-slot j)
    by unfold site; ring, abs_mul, abs_of_pos (by positivity : 0 < 3*distance L)]
  exact le_mul_of_one_le_right (by positivity) (vil hij)
lemma xgn (hL : 1000 ≤ L) : radius L ≤ distance L :=
  Real.exp_le_exp.mpr (by linarith)
lemma zgk (hd : d ≤ Real.exp (L/100)) (hy : |y| ≤ L/10) :
    xbh y * d ≤ radius L := by
  refine (mul_le_mul_of_nonneg_left hd (zbf y).le).trans ?_
  rw [xbh,radius,← Real.exp_add,Real.exp_le_exp]
  linarith [(abs_le.mp hy).1]
lemma vfu (hL : 1000 ≤ L) (hy : |y| ≤ L/10) :
    Real.exp (-L/3) ≤ xbh y :=
  Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2])
lemma zhh (hL : 1000 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100)) (j : Option (Fin n)) :
    |site L j| + radius L ≤ Real.exp (L/3) := by
  have hp : (slot j:ℝ) ≤ Real.exp (L/100) := (Nat.cast_le.mpr (zis j)).trans hn
  have hd : 0 < distance L := Real.exp_pos _
  have h₁ : |site L j| ≤ 3*Real.exp (L/100+L/4) := by
    rw [site,abs_of_nonneg (by positivity : 0 ≤ 3*(slot j:ℝ)*distance L),Real.exp_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) hd.le
  have h₂ : radius L ≤ Real.exp (L/100+L/4) := Real.exp_le_exp.mpr (by linarith)
  have h₃ : 4 ≤ Real.exp (L/3-(L/100+L/4)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  calc
    _ ≤ 4 * Real.exp (L/100+L/4) := by linarith
    _ ≤ Real.exp (L/3-(L/100+L/4)) * Real.exp (L/100+L/4) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,sub_add_cancel]
lemma zae (hL : 1000 ≤ L) {H : Option (Fin n) → za}
    (h : ∀ i, ∀ x ∈ (H i).S, |x-site L i| ≤ radius L) :
    vaf H (distance L) := by
  intro i j hij x hx y hy
  have h₁ := h i x hx
  have h₂ := h j y hy
  have ub := abs_sub_le (site L i) x (site L j)
  rw [abs_sub_comm (site L i) x] at ub
  linarith [wgu L hij,abs_sub_le x y (site L j),xgn hL]
lemma wbw (hL : 1000 ≤ L) (hn : (n:ℝ) ≤ Real.exp (L/100))
    {H : Option (Fin n) → za}
    (h : ∀ i, ∀ x ∈ (H i).S, |x-site L i| ≤ radius L) (i : Option (Fin n))
    (x : ℝ) (hx : x ∈ (H i).S) : |x| ≤ Real.exp (L/3) := by
  have hh := abs_add_le (x-site L i) (site L i)
  rw [sub_add_cancel] at hh
  linarith only [hh,h i x hx,zhh hL hn i]
lemma zca (hL : 1000 ≤ L) : zaa L ≤ 1/8 := by
  rw [zaa,neg_mul,neg_div,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by linarith : 8 ≤ 9*L/10+1).trans (Real.add_one_le_exp _))
lemma zbq (hL : 1000 ≤ L) :
    zaa L * Real.exp (L/3)^2 + xp (1000*L) ≤ xp L := by
  have he : zaa L * Real.exp (L/3)^2 = Real.exp (-7*L/30) := by
    rw [zaa,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,xp,xp]
  have hp : Real.exp (-(1000*L)/5) ≤ Real.exp (-7*L/30) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq : 2 ≤ Real.exp (L/30) :=
    (by linarith : 2 ≤ L/30+1).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp (L/30)*Real.exp (-7*L/30) := by
      linarith only [hp,mul_le_mul_of_nonneg_right hq (Real.exp_pos (-7*L/30)).le]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma zgj (hL : 1000 ≤ L) :
    zaa L + xp (1000*L) ≤ xp L := by
  have he : 1 ≤ Real.exp (L/3)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith))
  have hu : 0 ≤ zaa L := (Real.exp_pos _).le
  linarith only [le_mul_of_one_le_right hu he,zbq hL]
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
def wad (P Q : za) (u : ℝ) := if 0 ≤ u then P else Q
lemma wdp (h : zbt m d L P Q) : zbt m d L Q P :=
  ⟨h.xix,h.zin,h.right,h.left,h.ziw,h.vhs,
    h.matched.right,h.matched.left,fun j hj => (h.matched.vba j hj).symm⟩
lemma wg (h : Batch m d L A B w t) : Batch m d L B A w t :=
  ⟨h.card,h.wck,h.floor,h.shift,fun i => wdp (h.wdf i)⟩
lemma xer (h : zbt m d L P Q) (u : ℝ) :
    zbt m d L (wad P Q u) (wad Q P u) := by
  unfold wad
  split
  · exact h
  exact wdp h
lemma vfs (P Q : za) (u x : ℝ) :
    |u| * (wad P Q u).xb x - |u| * (wad Q P u).xb x =
      u * (P.xb x - Q.xb x) := by
  by_cases h : 0 ≤ u
  · simp only [wad,if_pos h,abs_of_nonneg h,mul_sub]
  simp only [wad,if_neg h,abs_of_neg (lt_of_not_ge h)]
  ring
lemma weight_pos (h : Batch m d L A B w t) (i : Fin n) : 0 < |w i| :=
  (Real.exp_pos _).trans_le (h.floor i)
lemma xac (h : Batch m d L A B w t) (i : Fin n) : |w i| ≤ zaa L :=
  (Finset.single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans h.wck
def row (P : za) (h : Batch m d L A B w t) : Option (Fin n) → za
  | none => P
  | some i => xk (wad (A i) (B i) (w i)) (site L (some i))
      (zbf (t i)) (weight_pos h i)
def attach (P : za) (h : Batch m d L A B w t) := combine (row P h)
lemma wcn (P : za) (h : Batch m d L A B w t) (i : Fin n) :
    (row P h (some i)).total = |w i| := by
  rw [row,zer,(xer (h.wdf i) (w i)).zin,mul_one]
lemma zbc (P : za) (h : Batch m d L A B w t) :
    (attach P h).total = P.total + ∑ i, |w i| := by
  rw [attach,zfq,Fintype.sum_option]
  simp only [wcn]
  rfl
lemma vik (P Q : za) (h : Batch m d L A B w t) (x : ℝ) :
    (∑ j, ((row P h j).xb x - (row Q (wg h) j).xb x)) =
      P.xb x - Q.xb x + wai A B w t x := by
  rw [Fintype.sum_option,wai,row,row]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row,row,vcy,vcy,vfs]
lemma xch (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100))
    (hp : wk m L P Q) (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).we (row Q (wg h) i) (site L i) (radius L) m := by
  cases i with
  | none =>
    have he : site L (none : Option (Fin n)) = 0 := by simp [site,slot]
    rw [row,row,he]
    exact hp.matched.mono (Real.exp_le_exp.mpr (by linarith))
  | some i =>
    rw [row,row]
    exact (zcy (xer (h.wdf i) (w i)).matched _ (zbf (t i))
      (weight_pos h i)).mono (zgk hd (h.shift i))
lemma xat (hL : 1000 ≤ L) (hp : P.wa (5*L))
    (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).wa (5000*L) := by
  cases i with
  | none =>
    rw [row]
    exact ⟨hp.total_le,fun x hx =>
      le_trans (Real.exp_le_exp.mpr (by linarith)) (hp.floor x hx)⟩
  | some i =>
    refine ⟨by rw [wcn]; linarith only [xac h i,zca hL],?_⟩
    intro x hx
    rw [row,vbe] at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [row,xax]
    refine le_trans ?_ (mul_le_mul (h.floor i)
      ((xer (h.wdf i) (w i)).left.floor z hz) (Real.exp_pos _).le (abs_nonneg _))
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
lemma xep (hL : 1000 ≤ L) (hp : P.zh (Real.exp (-L/3000)))
    (h : Batch m d L A B w t) (i : Option (Fin n)) :
    (row P h i).zh (Real.exp (-L/3)) := by
  cases i with
  | none =>
    rw [row]
    exact fun x hx z hz hxz => le_trans (Real.exp_le_exp.mpr (by linarith)) (hp x hx z hz hxz)
  | some i =>
    rw [row]
    intro x hx z hz hne
    exact (vfu hL (h.shift i)).trans
      (vch (xer (h.wdf i) (w i)).vhs _ _ _ x hx z hz hne)
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
open CloudLimit
variable {M ε : ℝ}
structure Safe (M x ε L : ℝ) (P Q : za) : Prop where
  mass : P.total + xp L ≤ 2
  xhe : P.moment 2 + xp L ≤ M
  xhc : Q.moment 2 + xp L ≤ M
  big : 1/4 ≤ P.w x
  gap : ∀ y, Q.w y + ε ≤ P.w x
structure State (m : ℕ) (M x ε L : ℝ) (P Q : za) : Prop where
  ready : wk m L P Q
  safe : Safe M x ε L P Q
  small : Small (P.xb - Q.xb) (Real.exp (-L))
lemma vav (P : za) (h : Batch m d L A B w t) :
    P.wab (attach P h) := xce (row P h) none
lemma wcc (hL : 1000 ≤ L) (hm : P.total + xp L ≤ 2)
    (h : Batch m d L A B w t) :
    (attach P h).total + xp (1000*L) ≤ 2 := by
  have hb : (∑ i, |w i|) ≤ zaa L := h.wck
  rw [zbc]
  linarith only [hm,hb,zgj hL]
lemma wcu (hL : 1000 ≤ L) (h : Batch m d L A B w t)
    (hr : ∀ i, ∀ z ∈ (row P h i).S, |z-site L i| ≤ radius L)
    (hm : P.moment 2 + xp L ≤ M) :
    (attach P h).moment 2 + xp (1000*L) ≤ M := by
  have hs : (∑ i : Fin n, (row P h (some i)).moment 2) ≤
      zaa L * Real.exp (L/3)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.wck (sq_nonneg _))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hg := vhz (row P h (some i)) (wbw hL h.card hr (some i))
    rwa [wcn] at hg
  rw [attach,zbj,Fintype.sum_option,row]
  linarith only [hm,hs,zbq hL]
lemma vga (hL : 1000 ≤ L) (he : ε ≤ 1/8) (hs : Safe M x ε L P Q)
    (h : Batch m d L A B w t) (sep : vaf (row Q (wg h)) (distance L))
    (y : ℝ) : (attach Q (wg h)).w y + ε ≤ (attach P h).w x := by
  have hd : 0 < distance L := Real.exp_pos _
  refine le_trans ?_ (vav P h x)
  by_cases hy : y ∈ (attach Q (wg h)).S
  · obtain ⟨j,hj⟩ := waf.mp hy
    rw [attach,xex sep hd hj]
    cases j with
    | none => exact hs.gap y
    | some i =>
      have hi := xdr (row Q (wg h) (some i)) y
      rw [wcn] at hi
      linarith only [hi,he,hs.big,xac h i,zca hL]
  rw [(attach Q (wg h)).off y hy]
  linarith only [he,hs.big]
lemma zgs (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100)) (he : ε ≤ 1/8)
    (hp : wk m L P Q) (hs : Safe M x ε L P Q) (h : Batch m d L A B w t) :
    Safe M x ε (1000*L) (attach P h) (attach Q (wg h)) := by
  have hm := xch hL hd hp h
  exact ⟨wcc hL hs.mass h,
    wcu hL h (fun i => (hm i).left) hs.xhe,
    wcu hL (wg h) (fun i => (hm i).right) hs.xhc,
    hs.big.trans (vav P h x),
    vga hL he hs h (zae hL (fun i => (hm i).right))⟩
lemma wgq (hL : 1000 ≤ L) (hd : d ≤ Real.exp (L/100))
    (hp : wk m L P Q) (hmass : P.total + xp L ≤ 2)
    (h : Batch m d L A B w t) :
    wk m (1000*L) (attach P h) (attach Q (wg h)) := by
  have ht : (attach P h).total = (attach Q (wg h)).total := by
    rw [zbc,zbc,hp.equal]
  have hl : 1 ≤ (attach P h).total := by
    rw [zbc]
    exact hp.lower.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hu : (attach P h).total ≤ 2 := by
    have hv : 0 < xp (1000*L) := Real.exp_pos _
    linarith only [hv,wcc hL hmass h]
  have hm := xch hL hd hp h
  have hR : Real.exp (-L/3) ≤ distance L := Real.exp_le_exp.mpr (by linarith)
  have hh (i : Option (Fin n)) := (hm i).left
  have hk (i : Option (Fin n)) := (hm i).right
  refine ⟨ht,hl,?_,?_,?_,?_,?_⟩
  · rw [show 5*(1000*L) = 5000*L by ring]
    exact xbl (xat hL hp.left h) hu
  · rw [show 5*(1000*L) = 5000*L by ring]
    exact xbl (xat hL hp.right (wg h)) (ht.symm.trans_le hu)
  · rw [show -(1000*L)/3000 = -L/3 by ring]
    exact xcj (xep hL hp.xhy h) hR (zae hL hh)
  · rw [show -(1000*L)/3000 = -L/3 by ring]
    exact xcj (xep hL hp.zic (wg h)) hR (zae hL hk)
  rw [show 1000*L/3000 = L/3 by ring]
  refine ⟨?_,?_,wfw (site L) hm⟩
  · intro x hx
    obtain ⟨i,hi⟩ := waf.mp hx
    rw [sub_zero]
    exact wbw hL h.card hh i x hi
  intro x hx
  obtain ⟨i,hi⟩ := waf.mp hx
  rw [sub_zero]
  exact wbw hL h.card hk i x hi
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
def vz {n : ℕ} (H J : Option (Fin n) → za) : ℝ → ℝ :=
  ((combine H).xb - (combine J).xb) -
    fun x => ∑ i, ((H i).xb x - (J i).xb x)
def wbg (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (H J : Option (Fin n) → za),
    (n:ℝ) ≤ Real.exp (L/100) →
    (combine H).wa (5000*L) → (combine J).wa (5000*L) →
    (∀ i, (H i).wa (5000*L)) → (∀ i, (J i).wa (5000*L)) →
    vaf H (distance L) → vaf J (distance L) →
    (∀ i, (H i).we (J i) (site L i) (radius L) m) →
    Small (vz H J) (Real.exp (-2000*L))
def Initial (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∃ (M x ε : ℝ) (P Q : za),
    0 < ε ∧ ε ≤ 1/8 ∧ State m M x ε L P Q
def Step (m : ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (M x ε : ℝ) (P Q : za),
    ε ≤ 1/8 → State m M x ε L P Q →
    ∃ P' Q' : za, P.wab P' ∧ Q.wab Q' ∧ State m M x ε (1000*L) P' Q'
lemma wgs (hL : 1000 ≤ L) :
    Real.exp (-2000*L) + Real.exp (-1500*L) ≤ Real.exp (-(1000*L)) := by
  have h1 := Real.exp_le_exp.mpr (show -2000*L ≤ -1500*L by linarith)
  have h2 : 2 ≤ Real.exp (500*L) := by linarith only [Real.add_one_le_exp (500*L),hL]
  calc
    _ ≤ 2 * Real.exp (-1500*L) := by linarith only [h1]
    _ ≤ Real.exp (500*L) * Real.exp (-1500*L) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf
lemma xdl (syn : wcf Small m d) (inter : wbg m) :
    Step m := by
  filter_upwards [syn,inter,eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (100*d)]
    with L hs hi hL hD M x ε P Q he st
  have hd : d ≤ Real.exp (L/100) := by linarith only [hD,Real.add_one_le_exp (L/100)]
  obtain ⟨n,A,B,w,t,h,ha⟩ := hs P Q st.ready st.small
  have hp := wgq hL hd st.ready st.safe.mass h
  have hm := xch hL hd st.ready h
  have hh := hp.left
  have hk := hp.right
  rw [show 5*(1000*L) = 5000*L by ring] at hh hk
  have hx := hi n (row P h) (row Q (wg h)) h.card hh hk
    (xat hL st.ready.left h) (xat hL st.ready.right (wg h))
    (zae hL fun i => (hm i).left)
    (zae hL fun i => (hm i).right) hm
  refine ⟨_,_,vav P h,vav Q (wg h),hp,
    zgs hL hd he st.ready st.safe h,?_⟩
  have eq : vz (row P h) (row Q (wg h)) +
      (P.xb - Q.xb + wai A B w t) =
      (attach P h).xb - (attach Q (wg h)).xb := by
    funext z
    simp only [vz,attach,Pi.add_apply,Pi.sub_apply,vik,sub_add_cancel]
  have hb := (hx.add ha).mono (wgs hL)
  rwa [eq] at hb
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace LatticeCloud
variable {P Q : za} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}
def wy (m : ℕ) : ℝ := 1/(2*((m:ℝ)+1))
lemma vac (m : ℕ) : 0 < wy m := by unfold wy; positivity
def source (m : ℕ) : za where
  S := nodes m
  w := fun x => if x ∈ nodes m then wy m + if x = node m then 1/2 else 0 else 0
  nonempty := ⟨_,vfg m⟩
  pos := by
    intro x hx
    rw [if_pos hx]
    exact add_pos_of_pos_of_nonneg (vac m) (by split <;> norm_num)
  off := fun _ h => if_neg h
lemma wax (hx : x ∈ nodes m) :
    (source m).w x = wy m + if x = node m then 1/2 else 0 := if_pos hx
lemma zcz (x : ℝ) (hx : x ∈ (source m).S) : wy m ≤ (source m).w x := by
  rw [wax hx]
  exact le_add_of_nonneg_right (by split <;> norm_num)
lemma wga (m : ℕ) (x : ℝ) : (source m).w x ≤ wy m + 1/2 := by
  by_cases h : x ∈ (source m).S
  · rw [wax h]
    split <;> linarith
  rw [(source m).off x h]
  linarith [vac m]
lemma vbv (m : ℕ) : (source m).total = 1 := by
  have h : (source m).total =
      ∑ x ∈ nodes m, (wy m + if x = node m then 1/2 else 0) :=
    Finset.sum_congr rfl (fun _ hx => wax hx)
  rw [h,Finset.sum_add_distrib,Finset.sum_const,xhi,nsmul_eq_mul,
    Finset.sum_ite_eq',if_pos (xba (le_refl m)),wy]
  push_cast
  have hp : 0 < (m:ℝ)+1 := by positivity
  field_simp
  ring
lemma vby (m : ℕ) : (source m).zh 1 :=
  fun _ hx _ hy hn => zfk hx hy hn
lemma xfp (m : ℕ) : vez (source m) (delta m) := by
  intro x hx
  exact if_neg hx
lemma xhw (hm : 1 ≤ m) (ha : Real.exp (-a) ≤ wy m / 2)
    (hb : 0 < b) :
    ∃ (ε : ℝ) (P : za), 0 < ε ∧ ε ≤ 1/8 ∧ P.S = (source m).S ∧
      P.total = 1 ∧ P.wa a ∧ P.zh 1 ∧
      P.we (source m) 0 (m+1) m ∧ P.variation (source m) ≤ b ∧
      1/4 ≤ P.w (node m) ∧ ∀ y, (source m).w y + ε ≤ P.w (node m) := by
  obtain ⟨τ,ht,he,hl,hu⟩ := xgk (source m) (delta m) (half_pos (vac m)) hb
  let P := vai (source m) (delta m) τ
  have hs : P.S = (source m).S := zar _ _ _
  have h := whe (xfp m) (vac m) zcz ht hl
  have hj : P.we (source m) 0 (m+1) m := by
    refine vct (τ:=τ) hs.subset (Finset.Subset.refl _) fun x => ?_
    rw [show P.w x = _ from h.weight x,add_sub_cancel_left]
  have hw : P.w (node m) = wy m + 1/2 + τ := by
    rw [show P.w (node m) = _ from h.weight _,wax (xba (le_refl m)),
      if_pos rfl,whh,mul_one]
  have ht1 := (xcs hm hj).trans (vbv m)
  refine ⟨τ,P,ht,he,hs,ht1,⟨by linarith only [ht1],?_⟩,?_,hj,h.variation.trans hu,?_,?_⟩
  · intro x hx
    exact ha.trans (h.floor x (hs ▸ hx))
  · rw [za.zh,hs]
    exact vby m
  · linarith only [hw,vac m,ht]
  intro y
  linarith only [hw,wga m y]
end LatticeCloud
namespace Placement
variable {m : ℕ}
def xdd (m : ℕ) : Prop :=
  ∀ᶠ a : ℝ in atTop, ∀ d : ℝ, 1 ≤ d → ∀ b : ℝ, 0 < b →
    ∃ η > 0, ∀ P Q : za, P.S = Q.S → P.wa a → Q.wa a →
      P.zh 1 → Q.zh 1 → P.we Q 0 d m → P.variation Q ≤ η →
      Small (P.xb - Q.xb) b
open LatticeCloud
lemma xgh (hm : 1 ≤ m) (est : xdd m) : Initial m := by
  obtain ⟨a,ha,hτ⟩ := (est.and (eventually_ge_atTop (-Real.log (wy m/2)))).exists
  have hf : Real.exp (-a) ≤ wy m/2 := by
    rw [← Real.exp_log (half_pos (vac m))]
    exact Real.exp_le_exp.mpr (by linarith only [hτ])
  have hq : (source m).wa a := by
    refine ⟨by rw [vbv]; norm_num,fun x hx => hf.trans ?_⟩
    linarith only [vac m,zcz x hx]
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (3000*(m:ℝ))] with L hL hM
  have hl : 0 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc (P : za) (hp : P.wa a) : P.wa (5*L) :=
    ⟨hp.total_le,fun x hx => (Real.exp_le_exp.mpr (by linarith only [hL,hl])).trans
      (hp.floor x hx)⟩
  have hs (P : za) (hp : P.zh 1) : P.zh (Real.exp (-L/3000)) :=
    fun x hx y hy hxy => le_trans (Real.exp_le_one_iff.mpr (by linarith)) (hp x hx y hy hxy)
  obtain ⟨η,hη,hh⟩ := ha (m+1) (by simp) _ (Real.exp_pos (-L))
  obtain ⟨ε,P,he,he',hsame,ht,hp,hps,hj,hv,hb,hg⟩ := xhw hm hf hη
  have hr : xp L ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨max (P.moment 2) ((source m).moment 2) + xp L,LatticeCloud.node m,ε,P,source m,he,he',
    ⟨ht.trans (vbv m).symm,ht.ge,hc _ hp,hc _ hq,hs _ hps,hs _ (vby m),
      hj.mono ?_⟩,
    ⟨by linarith only [ht,hr],add_le_add_left (le_max_left _ _) _,
      add_le_add_left (le_max_right _ _) _,hb,hg⟩,hh P _ hsame hp hq hps (vby m) hj hv⟩
  linarith only [hM,Real.add_one_le_exp (L/3000)]
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
variable {β K c₀ η : ℝ}
lemma vdg {z₁ z₂ : ℂ} (hp : P.wa a) (hq : Q.wa a)
    (h : ‖z₁‖ ≤ 10^10 * a^4 * Real.exp x * P.total)
    (k : ‖z₂‖ ≤ 10^10 * a^4 * Real.exp x * Q.total) :
    ‖z₁-z₂‖ ≤ 4 * 10^10 * a^4 * Real.exp x := by
  refine (norm_sub_le ..).trans ((add_le_add h k).trans ?_)
  rw [← mul_add]
  have h' : P.total + Q.total ≤ 4 := by linarith only [hp.total_le,hq.total_le]
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by ring)
lemma zhy (hu : 0 < u) : u^3 * Real.exp (-u/128) ≤ 384^3 := by
  have h : u ≤ 384 * Real.exp (u/384) := by linarith only [Real.add_one_le_exp (u/384)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h 3) (Real.exp_pos _).le) ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num [show 3*(u/384)+ -u/128 = 0 by ring]
lemma zfw (hu : 0 < u) (hx : 0 ≤ x) (hβ : 0 < β)
    (hk : 0 ≤ K) (hc : 0 ≤ c₀) (he : 0 ≤ η)
    (h₁ : c₀ * η ≤ β) (h₂ : c₀*K*384^3*η ≤ β^2)
    (hx₁ : x ≤ c₀ * u * η) (hx₂ : x ≤ K * Real.exp (-u/128)) :
    x ≤ β * min u u⁻¹ := by
  rw [mul_min_of_nonneg _ _ hβ.le]
  refine le_min (hx₁.trans ?_) ((le_mul_inv_iff₀ hu).mpr ?_)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ hu.le
  apply (sq_le_sq₀ (mul_nonneg hx hu.le) hβ.le).mp
  calc
    (x*u)^2 = x*x*u^2 := by ring
    _ ≤ (c₀*u*η)*(K*Real.exp (-u/128))*u^2 := by gcongr
    _ = c₀*K*(u^3*Real.exp (-u/128))*η := by ring
    _ ≤ c₀*K*384^3*η := by gcongr; exact zhy hu
    _ ≤ _ := h₂
lemma xcf {s : ℂ} (hs : zb a s) : 0 < ‖s‖ :=
  hs.pos.trans_le (Complex.re_le_norm _)
theorem wev (m : ℕ) (ha : 16 ≤ a) (hd : 1 ≤ d) (hb : 0 < β) :
    ∃ η > 0, ∀ P Q : za, P.wa a → Q.wa a →
      P.zh 1 → Q.zh 1 → P.we Q 0 d m → P.variation Q ≤ η →
      ∀ s, zb a s → ‖P.B s - Q.B s‖ ≤ β * min ‖s‖ ‖s‖⁻¹ := by
  let C := 2*(d+2*a*d)^2
  let D := 4*10^10*a^4
  have ha' : 0 < a := by linarith
  have hd' : 0 < d := by linarith
  have hc : 0 < C := by unfold C; positivity
  have hk : 0 < D := by unfold D; positivity
  refine ⟨min (β/C) (β^2/(C*D*384^3)),by positivity,?_⟩
  intro P Q hp hq hps hqs hm he s hs
  have h1 := (le_div_iff₀ hc).mp (he.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
  rw [mul_comm] at h1 h2
  refine zfw (xcf hs) (norm_nonneg _) hb hk.le hc.le
    (P.wac Q) h1 h2 ?_ ?_
  · have h := (hp.zv hs).zbl (hq.zv hs) hs.pos hs.norm_le hd'.le
      (by simpa only [sub_zero] using hm.left) (by simpa only [sub_zero] using hm.right)
    exact h.trans_eq (by unfold C; ring)
  have h := vdg hp hq (hp.waj hs zero_le_one hps)
    (hq.waj hs zero_le_one hqs)
  simpa only [one_pow,mul_one] using h
lemma xfx (m : ℕ) (conv : xal Small) : xdd m := by
  filter_upwards [conv,eventually_ge_atTop (16:ℝ)] with a ha h₀ d hd b hb
  let β := b / Real.exp (3*a)
  have hp : 0 < β := by unfold β; positivity
  obtain ⟨η,hη,h⟩ := wev m h₀ hd hp
  refine ⟨η,hη,?_⟩
  intro P Q _ hP hQ hs ht hm hv
  have hh := ha (P.B - Q.B) (P.xb - Q.xb) β hp.le
    (fun _ hu => (hP.vg hu).sub (hQ.vg hu))
    (fun x => by simp only [Pi.sub_apply,Complex.ofReal_exp,za.vem,Complex.ofReal_sub])
    (h P Q hP hQ hs ht hm hv)
  exact hh.mono (div_mul_cancel₀ b (Real.exp_pos (3*a)).ne').le
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
lemma xfm (hL : 10^12 ≤ L) : 10^9*L ≤ Real.exp (L/6) := by
  have h₁ : 0 ≤ L := by linarith
  have h₂ : L/12 ≤ Real.exp (L/12) := by linarith only [Real.add_one_le_exp (L/12)]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [sq (Real.exp _),← Real.exp_add,show L/12 + L/12 = L/6 by ring] at h₃
  nlinarith only [h₃,mul_le_mul_of_nonneg_right hL h₁]
lemma vdp (hL : 10^12 ≤ L) (hb : a ≤ L) :
    a * (5000*L)^4 ≤ Real.exp (5*L) := by
  have hl : 0 ≤ L := by linarith
  have hh : 5000*L ≤ Real.exp L := by
    have h := (xfm hL).trans (Real.exp_le_exp.mpr (show L/6 ≤ L by linarith))
    linarith only [h,hl]
  have hc : a ≤ Real.exp L := by linarith only [hb,Real.add_one_le_exp L]
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hh 4) (by positivity)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  ring_nf
lemma vcl (hL : 10^12 ≤ L) (hu : 0 < u) (ht : u ≤ Real.exp (-L/3)) :
    √u * radius L ≤ Real.exp (-L/10) := by
  have ht' : √u ≤ Real.exp (-L/6) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt hu.le,sq,← Real.exp_add,show -L/6 + -L/6 = -L/3 by ring]
    exact ht
  refine (mul_le_mul_of_nonneg_right ht' (Real.exp_pos (3*L/50)).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
lemma vgq (hL : 10^12 ≤ L) (hm : 1000000 ≤ m) (hu : 0 < u)
    (ht : u ≤ Real.exp (-L/3)) :
    Real.exp (5*L) * (√u * radius L)^m ≤ Real.exp (-20000*L) * min u u⁻¹ := by
  have hl : 0 ≤ L := by linarith
  have h1 := ht.trans (Real.exp_le_one_iff.mpr (show -L/3 ≤ 0 by linarith))
  rw [min_eq_left (h1.trans ((one_le_inv₀ hu).mpr h1))]
  have hpos : 0 ≤ √u * radius L := by unfold radius; positivity
  have hs := pow_le_pow_left₀ hpos (vcl hL hu ht) (m-2)
  rw [← Real.exp_nat_mul] at hs
  have hm' : 300000 ≤ ((m-2:ℕ):ℝ) := by exact_mod_cast (by omega : 300000 ≤ m-2)
  have h₂ : (√u * radius L)^2 = u * Real.exp (3*L/25) := by
    rw [mul_pow,Real.sq_sqrt hu.le,radius,sq,← Real.exp_add]
    ring_nf
  calc
    _ = Real.exp (5*L) * ((√u * radius L)^2 * (√u * radius L)^(m-2)) := by
      rw [← pow_add,show 2 + (m-2) = m by omega]
    _ ≤ Real.exp (5*L) * ((u*Real.exp (3*L/25)) * Real.exp (((m-2:ℕ):ℝ)*(-L/10))) := by
      rw [h₂]
      gcongr
    _ = Real.exp (5*L+3*L/25+((m-2:ℕ):ℝ)*(-L/10))*u := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith only [hl,mul_le_mul_of_nonneg_right hm' hl]
lemma zgn (hL : 10^12 ≤ L) (hu : 0 < u) (ht : Real.exp (-L/3) ≤ u) :
    Real.exp (5*L) * Real.exp (-u * distance L ^ 2 / 128) ≤
      Real.exp (-20000*L) * min u u⁻¹ := by
  have hl : 0 ≤ L := by linarith
  have hv : 10^9*L ≤ u * distance L ^ 2 := by
    refine (xfm hL).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right ht (sq_nonneg (distance L))))
    rw [distance,sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have haux : 256 ≤ distance L ^ 2 := by
    rw [distance,sq,← Real.exp_add]
    linarith only [Real.add_one_le_exp (L/4+L/4),hL]
  have hw := mul_le_mul_of_nonneg_left haux hu.le
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le,← Real.exp_add]
  refine le_min ?_ ((le_mul_inv_iff₀ hu).mpr ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hv,hl]
  refine le_trans (mul_le_mul_of_nonneg_left (show u ≤ Real.exp u by
    linarith only [Real.add_one_le_exp u]) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hv,hw,hl]
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
variable {H J : Option (Fin n) → za} {ζ : ℂ}
def vl (H J : Option (Fin n) → za) (z : ℂ) : ℂ :=
  ((combine H).B z - (combine J).B z) - ∑ i, ((H i).B z - (J i).B z)
lemma zed (H J : Option (Fin n) → za) (x : ℝ) :
    vl H J ↑(Real.exp x) = ↑(vz H J x) := by
  simp only [vl,vz,Pi.sub_apply,Complex.ofReal_exp,za.vem,
    Complex.ofReal_sub,Complex.ofReal_sum]
lemma zco (hp : (combine H).wa a) (hq : (combine J).wa a)
    (hH : ∀ i, (H i).wa a) (hJ : ∀ i, (J i).wa a)
    (hz : zb a ζ) : AnalyticAt ℂ (vl H J) ζ := by
  exact ((hp.vg hz).sub (hq.vg hz)).sub
    (Finset.analyticAt_fun_sum (f:=fun i z => (H i).B z - (J i).B z)
      Finset.univ (fun i _ => ((hH i).vg hz).sub ((hJ i).vg hz)))
lemma vdk (hp : (combine H).wa a) (hq : (combine J).wa a)
    (hH : ∀ i, (H i).wa a) (hJ : ∀ i, (J i).wa a)
    (hs : vaf H (distance L)) (ht : vaf J (distance L))
    (hz : zb a ζ) : ‖vl H J ζ‖ ≤
      4 * 10^10 * a^4 * Real.exp (-‖ζ‖ * distance L ^ 2 / 128) := by
  have hd : 0 ≤ distance L := (Real.exp_pos _).le
  have hh := hp.wgc hz (zac H) (fun i _ => hH i) hd
    (fun i _ j _ => hs i j)
  have hk := hq.wgc hz (zac J) (fun i _ => hJ i) hd
    (fun i _ j _ => ht i j)
  rw [vl,Finset.sum_sub_distrib,sub_sub_sub_comm]
  exact vdg hp hq hh hk
lemma zdo (hL : 10^12 ≤ L) (hc : 8 * za.vc ≤ L)
    (hm : 1000000 ≤ m)
    (hp : (combine H).wa (5000*L)) (hq : (combine J).wa (5000*L))
    (hH : ∀ i, (H i).wa (5000*L)) (hJ : ∀ i, (J i).wa (5000*L))
    (hs : vaf H (distance L)) (ht : vaf J (distance L))
    (hj : ∀ i, (H i).we (J i) (site L i) (radius L) m)
    (ζ : ℂ) (hz : zb (5000*L) ζ) :
    ‖vl H J ζ‖ ≤ Real.exp (-20000*L) * min ‖ζ‖ ‖ζ‖⁻¹ := by
  have hu := xcf hz
  rcases le_total ‖ζ‖ (Real.exp (-L/3)) with hl|hl
  · have hd := (vcl hL hu hl).trans (Real.exp_le_one_iff.mpr (by linarith))
    refine (za.wbv hz hp hq (zac H) (zac J)
      (fun i _ => hH i) (fun i _ => hJ i) (c:=site L) (fun i _ => hj i) hd).trans ?_
    exact (mul_le_mul_of_nonneg_right (vdp hL hc) (by unfold radius; positivity)).trans
      (vgq hL hm hu hl)
  refine (vdk hp hq hH hJ hs ht hz).trans ?_
  exact (mul_le_mul_of_nonneg_right (vdp hL (by linarith only [hL]))
    (Real.exp_pos _).le).trans (zgn hL hu hl)
lemma vcq (hm : 1000000 ≤ m) (conv : xal Small) :
    wbg m := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 conv
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10^12:ℝ),
    eventually_ge_atTop (8 * za.vc)] with L ht hL hc n H J _ hp hq hH hJ hs hv hj
  have he := hT (5000*L) (by linarith) (vl H J) (vz H J)
    (Real.exp (-20000*L)) (Real.exp_pos _).le
    (fun _ hz => zco hp hq hH hJ hz) (zed H J)
    (zdo hL hc hm hp hq hH hJ hs hv hj)
  apply he.mono
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace CloudLimit
variable {P Q : ℕ → za} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}
def law (P : ℕ → za) (β : ℝ) : Measure ℝ :=
  Measure.sum fun x => ENNReal.ofReal (β * weight P x) • Measure.dirac x
lemma xct (P : ℕ → za) (β x : ℝ) :
    law P β {x} = ENNReal.ofReal (β * weight P x) := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single x]
  · simp
  intro y hy
  simp [hy]
lemma Bounds.probability (h : Bounds P C) (hb : 0 < β) (ht : β * total P = 1) :
    IsProbabilityMeasure (law P β) := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hs : HasSum (fun x => β * weight P x) 1 := by
    rw [← ht]
    exact h.summable.hasSum.mul_left β
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hb.le (h.nn x)) hs.summable,
    hs.tsum_eq,ENNReal.ofReal_one]
lemma Bounds.zhd (h : Bounds P C) (β : ℝ) :
    ∃ S : Set ℝ, S.Countable ∧ law P β Sᶜ = 0 := by
  have hc := h.summable.countable_support
  refine ⟨_,hc,?_⟩
  rw [law,Measure.sum_apply _ hc.measurableSet.compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : weight P x = 0
  · simp [hx]
  simp [Measure.dirac_apply,hx]
lemma Bounds.zu (h : Bounds P C) (hb : 0 < β) :
    Integrable (fun x : ℝ => x^2) (law P β) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg x)).mpr ?_⟩
  rw [law,lintegral_sum_measure]
  have hn (x : ℝ) : 0 ≤ β * weight P x := mul_nonneg hb.le (h.nn x)
  have hs : Summable (fun x => β * weight P x * x^2) := by
    simpa only [mul_assoc] using h.xiv.mul_left β
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    ← ENNReal.ofReal_mul (hn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hn x) (sq_nonneg x)) hs]
  exact ENNReal.ofReal_lt_top
lemma Bounds.wdb (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β)) :
    HasSum (fun x => β * weight P x * f x) (∫ x, f x ∂law P β) := by
  have hn (x : ℝ) : 0 ≤ β * weight P x := mul_nonneg hb.le (h.nn x)
  unfold law at hi ⊢
  simpa only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    using hasSum_integral_measure hi
lemma Bounds.vbi (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β)) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, (P n).w x * f x) atTop
      (𝓝 (∫ x, f x ∂law P β)) :=
  h.vbt (h.wdb hb hi)
lemma Bounds.zim (h : Bounds P C) (hb : 0 < β) (hi : Integrable f (law P β))
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    β * ∑ x ∈ (P n).S, (P n).w x * f x ≤ ∫ x, f x ∂law P β := by
  have hs := h.wdb hb hi
  rw [Finset.mul_sum,← hs.tsum_eq]
  refine le_trans ?_ (hs.summable.sum_le_tsum (P n).S fun x _ =>
    mul_nonneg (mul_nonneg hb.le (h.nn x)) (hf x))
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.le n x) hb.le) (hf x)
end CloudLimit
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace CloudLimit
variable {P Q : ℕ → za} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}
variable [IsProbabilityMeasure (law P β)]
lemma Bounds.zeg (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => β * ∑ x ∈ (P n).S, wt (P n).w s y x) atTop
      (𝓝 (∫ x, K s x y ∂law P β)) :=
  h.vbi hb (xav _ s y).1
lemma Bounds.xgb (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => MMSE.center (P n).S (wt (P n).w s y)) atTop
      (𝓝 (average (law P β) s y)) := by
  have hi := xab ((second (h.zu hb)).integrable (by norm_num)) s y
  have hn : Tendsto (fun n => β * ∑ x ∈ (P n).S, wt (P n).w s y x * x) atTop
      (𝓝 (∫ x, K s x y * x ∂law P β)) := by
    simpa only [wt,mul_assoc] using h.vbi hb hi
  refine (hn.div (h.zeg hb s y) (xav _ s y).2.ne').congr'
    (Eventually.of_forall fun n => ?_)
  exact mul_div_mul_left _ _ hb.ne'
lemma Bounds.whi (h : Bounds P C) (hb : 0 < β) (s y t : ℝ) :
    Tendsto (fun n => β * xv (P n).S (wt (P n).w s y) t) atTop
      (𝓝 (MMSE.cost (law P β) s y t)) := by
  simpa only [xv,wt,MMSE.cost,mul_assoc] using
    h.vbi hb (wco (h.zu hb) s y t)
lemma Bounds.whn (h : Bounds P C) (hb : 0 < β) (s y : ℝ) :
    Tendsto (fun n => β * vn (P n).S (P n).w s y) atTop
      (𝓝 (risk (law P β) s y)) := by
  let t := average (law P β) s y
  have he := (h.zeg hb s y).mul (((h.xgb hb s y).sub_const t).pow 2)
  have hl := (h.whi hb s y t).sub he
  rw [show average (law P β) s y - t = 0 from sub_self _, zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at hl
  refine hl.congr' <| Eventually.of_forall fun n => ?_
  dsimp only
  rw [zck (xbf (P n).pos s y), vn]
  ring
lemma Bounds.xip (h : Bounds P C) (hb : 0 < β) (s y : ℝ) (n : ℕ) :
    β * vn (P n).S (P n).w s y ≤ risk (law P β) s y := by
  let t := average (law P β) s y
  refine (mul_le_mul_of_nonneg_left (vbq (xbf (P n).pos s y) t) hb.le).trans ?_
  simpa only [xv,wt,risk,MMSE.cost,t,mul_assoc] using h.zim hb
    (wco (h.zu hb) s y t)
    (fun x => mul_nonneg (vcd s x y).le (sq_nonneg _)) n
lemma Bounds.xgy (h : Bounds P C) (hb : 0 < β) (s : ℝ) :
    Tendsto (fun n => β * (P n).value s) atTop (𝓝 (mmse (law P β) s)) := by
  let F := fun n y => β * vn (P n).S (P n).w s y
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    ((vhv (P n).pos s).const_mul β).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ y ∂volume, ‖F n y‖ ≤ risk (law P β) s y := by
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.le (wgk (P n).pos s y))]
    exact h.xip hb s y n
  have ht := tendsto_integral_of_dominated_convergence (risk (law P β) s) hmeas
    (wcq (h.zu hb) s) hle (ae_of_all _ fun y => h.whn hb s y)
  simpa only [F, integral_const_mul, za.value, vdj, mmse] using ht
lemma Bounds.wcs (h : Bounds P C) (hb : 0 < β) (t : ℝ) :
    Tendsto (fun n => β * (P n).xb t) atTop
      (𝓝 (Real.exp t * mmse (law P β) (Real.exp t))) := by
  refine ((h.xgy hb (Real.exp t)).const_mul (Real.exp t)).congr'
    (Eventually.of_forall fun n => ?_)
  exact mul_left_comm _ _ _
end CloudLimit
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace CloudLimit
variable {P Q : ℕ → za} {C M β x ε s y : ℝ} {v f : ℝ → ℝ}
lemma wgz (hP : Bounds P C) (hQ : Bounds Q C)
    (ht : ∀ n, (P n).total = (Q n).total) : total P = total Q :=
  tendsto_nhds_unique_of_eventuallyEq hP.xdt hQ.xdt (Eventually.of_forall ht)
lemma wim (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β) (he : 0 < ε)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x) (y : ℝ) :
    law Q β {y} < law P β {x} := by
  have h := le_of_tendsto_of_tendsto' ((hQ.point y).add_const ε) (hP.point x)
    (fun n => hg n y)
  have hlt := (lt_add_of_pos_right (weight Q y) he).trans_le h
  rw [xct,xct]
  rw [lt_iff_not_ge, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb.le (hQ.nn y))]
  exact (mul_lt_mul_of_pos_left hlt hb).not_ge
lemma xft (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β) (he : 0 < ε)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x) :
    ¬ vw (law P β) (law Q β) := by
  rintro ⟨b,η,_,hm⟩
  let f := fun z : ℝ => b + η*z
  have h := wim hP hQ hb he hg (f x)
  apply h.not_ge
  rw [hm, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  exact measure_mono (singleton_subset_iff.mpr (mem_preimage.mpr (mem_singleton _)))
lemma vey (hP : Bounds P C) (hQ : Bounds Q C) (hb : 0 < β)
    [IsProbabilityMeasure (law P β)] [IsProbabilityMeasure (law Q β)]
    (hv : ∀ t : ℝ, Tendsto (fun n => (P n).xb t - (Q n).xb t) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) : mmse (law P β) s = mmse (law Q β) s := by
  have ht := (hP.wcs hb (Real.log s)).sub (hQ.wcs hb (Real.log s))
  have hz := (hv (Real.log s)).const_mul β
  have heq := tendsto_nhds_unique_of_eventuallyEq ht hz
    (Eventually.of_forall fun _ => (mul_sub _ _ _).symm)
  rw [Real.exp_log hs,mul_zero,sub_eq_zero] at heq
  exact mul_left_cancel₀ hs.ne' heq
end CloudLimit
open CloudLimit
theorem xar {P Q : ℕ → za} {C x ε : ℝ} (he : 0 < ε)
    (hP : ∀ n, (P n).wab (P (n+1))) (hQ : ∀ n, (Q n).wab (Q (n+1)))
    (ht : ∀ n, (P n).total = (Q n).total)
    (hm : ∀ n, (P n).total ≤ C)
    (h2 : ∀ n, (P n).moment 2 ≤ C ∧ (Q n).moment 2 ≤ C)
    (hg : ∀ n, ∀ y, (Q n).w y + ε ≤ (P n).w x)
    (hv : ∀ t : ℝ, Tendsto (fun n => (P n).xb t - (Q n).xb t) atTop (𝓝 0)) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  have p : Bounds P C := ⟨hP,hm,fun n => (h2 n).1⟩
  have q : Bounds Q C := ⟨hQ,fun n => (ht n).symm.trans_le (hm n),fun n => (h2 n).2⟩
  let β := (total P)⁻¹
  have hb : 0 < β := inv_pos.mpr p.xbn
  have hβ : β * total P = 1 := inv_mul_cancel₀ p.xbn.ne'
  haveI hp := p.probability hb hβ
  haveI hq := q.probability hb (by rw [← wgz p q ht]; exact hβ)
  obtain ⟨A,hA,ha⟩ := p.zhd β
  obtain ⟨B,hB,hb'⟩ := q.zhd β
  exact ⟨law P β,law Q β,hp,hq,p.zu hb,q.zu hb,
    vey p q hb hv,xft p q hb he hg,A,B,hA,hB,ha,hb'⟩
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Placement
variable {P Q : za} {m n k : ℕ} {a b c d e L u v x y z s : ℝ}
  {A B : Fin n → za} {w t : Fin n → ℝ}
variable {M T ε : ℝ}
structure ziy (m : ℕ) (M x ε T : ℝ) where
  level : ℝ
  P : za
  Q : za
  xc : T ≤ level
  valid : State m M x ε level P Q
lemma iterate (first : Initial m) (next : Step m) :
    ∃ (M x ε : ℝ) (L : ℕ → ℝ) (P Q : ℕ → za),
      0 < ε ∧ Tendsto L atTop atTop ∧
      (∀ n, (P n).wab (P (n+1))) ∧ (∀ n, (Q n).wab (Q (n+1))) ∧
      ∀ n, State m M x ε (L n) (P n) (Q n) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (next.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨L,⟨M,x,ε,P,Q,he,hε,h⟩,hL⟩ := (first.and (eventually_ge_atTop T)).exists
  let X := ziy m M x ε T
  let start : X := ⟨L,P,Q,hL,h⟩
  have hs (s : X) : ∃ r : X, s.level + 1 ≤ r.level ∧
      s.P.wab r.P ∧ s.Q.wab r.Q := by
    obtain ⟨nx,sl⟩ := hT _ s.xc
    obtain ⟨P',Q',hp,hq,h'⟩ := nx M x ε s.P s.Q hε s.valid
    have h1 : s.level + 1 ≤ 1000*s.level := by linarith only [sl]
    exact ⟨⟨_,P',Q',s.xc.trans (by linarith only [h1]),h'⟩,h1,hp,hq⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hs
  let g : ℕ → X := fun n => f^[n] start
  have hg (n : ℕ) : (g n).level + 1 ≤ (g (n+1)).level ∧
      (g n).P.wab (g (n+1)).P ∧ (g n).Q.wab (g (n+1)).Q := by
    rw [show g (n+1) = f (g n) from Function.iterate_succ_apply' f n start]
    exact hf _
  refine ⟨M,x,ε,fun n => (g n).level,fun n => (g n).P,fun n => (g n).Q,he,?_,
    fun n => (hg n).2.1,fun n => (hg n).2.2,fun n => (g n).valid⟩
  refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
  intro n
  change (n:ℝ) ≤ (g n).level
  induction n with
  | zero => exact (by norm_num : ((0:ℕ):ℝ) ≤ 1).trans (hT _ (g 0).xc).2
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih 1).trans (hg n).1
lemma wch (first : Initial m) (next : Step m) (inv : Inversion Small) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨M,x,ε,L,P,Q,he,ht,hP,hQ,h⟩ := iterate first next
  refine xar (C:=max M 2) (x:=x) he hP hQ
    (fun n => (h n).ready.equal) (fun n => (h n).ready.left.total_le.trans (le_max_right _ _))
    ?_ (fun n => (h n).safe.gap) ?_
  · intro n
    have hr : 0 < xp (L n) := Real.exp_pos _
    constructor
    · apply le_trans _ (le_max_left M 2)
      linarith only [hr,(h n).safe.xhe]
    apply le_trans _ (le_max_left M 2)
    linarith only [hr,(h n).safe.xhc]
  obtain ⟨K,_,hk⟩ := inv
  intro t
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hk _ _ _ (h n).small t)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ht)).const_mul K
end Placement
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
open Placement
theorem waq {m : ℕ} {d : ℝ} (hm : 1000000 ≤ m)
    (conv : xal Small) (inv : Inversion Small) (syn : wcf Small m d) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 :=
  wch (xgh (by omega) (xfx m conv))
    (xdl syn (vcq hm conv)) inv
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Quadrature
open scoped Interval
abbrev Vec (k : ℕ) := Fin k → ℝ
variable {k : ℕ} {b : ℝ} {f : ℝ → Vec k}
def sums (f : ℝ → Vec k) (b : ℝ) (n : ℕ) : Set (Vec k) :=
  (fun z : Vec n × Vec n => ∑ i, z.2 i • f (z.1 i)) ''
    (Icc 0 (fun _ => b) ×ˢ stdSimplex ℝ (Fin n))
lemma zha (hf : Continuous f) (b : ℝ) (n : ℕ) : IsClosed (sums f b n) := by
  have hc : IsCompact (Icc (0:Vec n) (fun _ => b) ×ˢ stdSimplex ℝ (Fin n)) :=
    isCompact_Icc.prod (isCompact_stdSimplex _ _)
  exact (hc.image (show Continuous (fun z : Vec n × Vec n => ∑ i, z.2 i • f (z.1 i))
    by fun_prop)).isClosed
lemma xgr (b : ℝ) (f : ℝ → Vec k) :
    convexHull ℝ (f '' Icc 0 b) ⊆ ⋃ n ∈ Finset.range (k+2), sums f b n := by
  intro x hx
  obtain ⟨ι,hi,z,w,hz,hind,hw,h1,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  have hn : Fintype.card ι < k+2 := by
    have hh := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [Vec,Module.finrank_pi,Nat.lt_succ_iff] using hh
  have hh (i : Fin (Fintype.card ι)) : ∃ y ∈ Icc 0 b, f y = z (e i) :=
    hz (mem_range_self (e i))
  choose t ht hft using hh
  refine mem_biUnion (Finset.mem_range.mpr hn) ?_
  refine ⟨(t,w ∘ e),⟨⟨fun i => (ht i).1,fun i => (ht i).2⟩,fun i => (hw (e i)).le,?_⟩,?_⟩
  · exact (e.sum_comp w).trans h1
  simp only [Function.comp_apply,hft]
  exact (e.sum_comp (fun i => w i • z i)).trans he
lemma zhp (hb : 0 < b) (hf : Continuous f) :
    ∃ n : ℕ, ∃ t w : Vec n, n ≤ k+1 ∧
      (∀ i, t i ∈ Icc 0 b) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = b ∧
      ∫ y in Ioc 0 b, f y = ∑ i, w i • f (t i) := by
  have hc := closure_minimal (xgr b f) (isClosed_biUnion_finset
    (fun i _ => zha hf b i))
  have h₀ : volume (Ioc 0 b) ≠ 0 := by rw [Real.volume_Ioc,sub_zero]; positivity
  have h : ∀ᵐ y ∂volume.restrict (Ioc 0 b), f y ∈ convexHull ℝ (f '' Icc 0 b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact subset_convexHull ℝ _ ⟨y,Ioc_subset_Icc_self hy,rfl⟩
  have hx := hc ((convex_convexHull ℝ _).set_average_mem_closure h₀
    (by rw [Real.volume_Ioc]; finiteness) h hf.integrableOn_Ioc)
  rw [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left hb.le] at hx
  obtain ⟨n,hn,⟨t,w⟩,⟨⟨ht,ht'⟩,hw,hs⟩,he⟩ := mem_iUnion₂.mp hx
  refine ⟨n,t,fun i => b*w i,Nat.le_of_lt_succ (Finset.mem_range.mp hn),
    fun i => ⟨ht i,ht' i⟩,fun i => mul_nonneg hb.le (hw i),?_,?_⟩
  · rw [← Finset.mul_sum,hs,mul_one]
  have hh := congrArg (b • ·) he
  simp only [Finset.smul_sum,smul_smul,mul_inv_cancel₀ hb.ne',one_smul] at hh
  exact hh.symm
lemma vba (hb : 0 < b) (k : ℕ) :
    ∃ n : ℕ, ∃ t w : Vec n, n ≤ k+1 ∧
      (∀ i, t i ∈ Icc 0 b) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = b ∧
      ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j := by
  let f : ℝ → Vec k := fun y j => y^j.val
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨n,t,w,hn,ht,hw,hs,he⟩ := zhp hb hf
  refine ⟨n,t,w,hn,ht,hw,hs,fun j hj => ?_⟩
  let e : Vec k →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨j,hj⟩
  rw [intervalIntegral.integral_of_le hb.le]
  change (∫ y in Ioc 0 b, e (f y)) = _
  rw [e.integral_comp_comm hf.integrableOn_Ioc,he,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl
end Quadrature
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace Quadrature
open scoped Interval
def xao (z : ℂ) (k : ℕ) := ∑ i ∈ Finset.range k, z ^ i / (i.factorial:ℂ)
lemma zdm (k : ℕ) : Continuous (fun z => xao z k) := by
  unfold xao
  fun_prop
lemma zef (z : ℂ) (k : ℕ) :
    ‖Complex.exp z - xao z k‖ ≤ Real.exp (Real.exp 1 * ‖z‖ - k) := by
  have ht : Tendsto (xao z) atTop (𝓝 (Complex.exp z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_tendsto (((ht.sub_const (xao z k)).norm).mul_const (Real.exp k))
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [xao,Finset.sum_range_sub_sum_range hn]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg
    (show 0 ≤ Real.exp 1 * ‖z‖ by positivity) n)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun i => k ≤ i) (Finset.range n)) (fun i _ _ => by positivity))
  refine Finset.sum_le_sum fun i hi => ?_
  have hki : k ≤ i := (Finset.mem_filter.mp hi).2
  have he : Real.exp (k:ℝ) ≤ (Real.exp 1)^i := by
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hki)
  rw [norm_div,norm_pow,Complex.norm_natCast,mul_pow]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  ring
variable {b : ℝ} {n k : ℕ} {t w : Vec n}
lemma zek (c : ℂ)
    (hm : ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j) :
    (∫ y : ℝ in 0..b, xao (c*y) k) = ∑ i, (w i:ℂ) * xao (c*t i) k := by
  let f (i : ℕ) (y : ℝ) := (c^i/(i.factorial:ℂ))*((y^i:ℝ):ℂ)
  have he (x : ℝ) : xao (c*x) k = ∑ i ∈ Finset.range k, f i x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    simp only [f,Complex.ofReal_pow]
    ring
  simp only [he,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum
    (fun i _ => (show Continuous (f i) by unfold f; fun_prop).intervalIntegrable _ _),
    Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold f
  refine (intervalIntegral.integral_const_mul (c^i/(i.factorial:ℂ))
    (fun x : ℝ => ((x^i:ℝ):ℂ)) (a:=0) (b:=b) (μ:=volume)).trans ?_
  erw [intervalIntegral.integral_ofReal (f:=fun x => x^i),hm i
    (Finset.mem_range.mp hi),Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]; ring
lemma wgn (hb : 0 < b) (ht : ∀ i, t i ∈ Icc 0 b) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = b)
    (hm : ∀ j < k, (∫ y : ℝ in 0..b, y^j) = ∑ i, w i * t i ^ j)
    (c : ℂ) {R : ℝ}
    (hr : ∀ y ∈ Icc 0 b, ‖Complex.exp (c*y) - xao (c*y) k‖ ≤ R) :
    ‖(∫ y : ℝ in 0..b, Complex.exp (c*y)) -
      ∑ i, (w i:ℂ)*Complex.exp (c*t i)‖ ≤ (2*b)*R := by
  let f (y : ℝ) := Complex.exp (c*y)
  let g (y : ℝ) := xao (c*y) k
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := (zdm k).comp
    (show Continuous (fun y : ℝ => c*y) by fun_prop)
  have h₁ : ‖(∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..b, g y‖ ≤ R*b := by
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hh (y : ℝ) (hy : y ∈ uIoc 0 b) : ‖f y-g y‖ ≤ R := by
      rw [uIoc_of_le hb.le] at hy
      exact hr _ (Ioc_subset_Icc_self hy)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans_eq
      (by rw [sub_zero,abs_of_pos hb])
  have h₂ : ‖(∑ i, (w i:ℂ)*g (t i)) - ∑ i, (w i:ℂ)*f (t i)‖ ≤ b*R := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g:=fun i => w i*R) (fun i _ => ?_)).trans_eq (by rw [← Finset.sum_mul,hs]))
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i),
      norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hr _ (ht i)) (hw i)
  change ‖(∫ y in (0:ℝ)..b, f y) - ∑ i, (w i:ℂ)*f (t i)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ y in (0:ℝ)..b, g y) _).trans
  refine (add_le_add h₁ ?_).trans_eq (show R*b+b*R = 2*b*R by ring)
  exact (show (∫ y in (0:ℝ)..b, g y) = ∑ i, (w i:ℂ)*g (t i) from zek c hm)
    ▸ h₂
end Quadrature
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
open scoped Interval
namespace Inverse
namespace Quadrature
def order (L : ℝ) := ⌈Real.exp 1 * 10^6 * L^3 + 10001*L⌉₊
lemma zgu : ∀ᶠ L : ℝ in atTop, (order L : ℝ) + 1 ≤ Real.exp (L/2000) := by
  have ht := (Real.tendsto_exp_div_pow_atTop 3).comp
    (tendsto_id.atTop_div_const (show (0:ℝ) < 2000 by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop ((Real.exp 1 * 10^6 + 10003)*2000^3)),
    eventually_ge_atTop (1:ℝ)] with L he hL
  have hp : 0 < L := by linarith only [hL]
  change _ ≤ Real.exp (L/2000) / (L/2000)^3 at he
  rw [le_div_iff₀ (by positivity)] at he
  have h₀ : Real.exp 1 * 10^6 * L^3 + 10001*L ≥ 0 := by positivity
  have h : L ≤ L^3 := le_self_pow₀ hL (by decide)
  have he' : Real.exp 1 * 10^6 * L^3 + 10003*L^3 ≤ Real.exp (L/2000) :=
    le_trans (le_of_eq (by ring)) he
  unfold order
  refine (add_le_add_left (Nat.ceil_lt_add_one h₀).le 1).trans ?_
  linarith only [he',hL,h]
lemma who {L : ℝ} (hL : 0 < L) {c : ℂ} (hc : ‖c‖ ≤ 10^7*L^2)
    (y : ℝ) (hy : y ∈ Icc 0 (L/10)) :
    ‖Complex.exp (c*y) - xao (c*y) (order L)‖ ≤ Real.exp (-(10001*L)) := by
  refine (zef _ _).trans (Real.exp_le_exp.mpr ?_)
  have hh : ‖c*y‖ ≤ 10^6 * L^3 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact (mul_le_mul hc hy.2 hy.1 (by positivity)).trans_eq (by ring)
  unfold order
  linarith only [Nat.le_ceil (Real.exp 1 * 10^6 * L^3 + 10001*L),
    mul_le_mul_of_nonneg_left hh (Real.exp_pos 1).le]
end Quadrature
theorem xea : ∀ᶠ L : ℝ in atTop, zaq L := by
  filter_upwards [Quadrature.zgu,eventually_gt_atTop (0:ℝ)] with L horder hL
  have hb : 0 < L/10 := by positivity
  obtain ⟨n,t,w,hn,ht,hw,hs,hm⟩ := Quadrature.vba hb (Quadrature.order L)
  refine ⟨n,t,w,le_trans (by exact_mod_cast hn) horder,ht,hw,hs,fun c hc => ?_⟩
  refine (Quadrature.wgn hb ht hw hs hm c (Quadrature.who hL hc)).trans ?_
  have h : 2 * (L/10) ≤ Real.exp L := by linarith only [Real.add_one_le_exp L,hL]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
structure Rule (L : ℝ) (n : ℕ) where
  t : Fin n → ℝ
  w : Fin n → ℝ
  size : (n:ℝ) ≤ Real.exp (L/2000)
  range : ∀ i, t i ∈ Icc 0 (L/10)
  pos : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = L/10
  approx : ∀ c : ℂ, ‖c‖ ≤ 10^7*L^2 →
    ‖(∫ v : ℝ in 0..(L/10), Complex.exp (c*v)) -
      ∑ i, (w i : ℂ)*Complex.exp (c*t i)‖ ≤ Real.exp (-10000*L)
variable {L j r ω x y : ℝ} {f : ℂ → ℂ}
lemma vim (hq : zaq L) : ∃ n : ℕ, Nonempty (Rule L n) := by
  obtain ⟨n,t,w,hn,ht,hw,hs,ha⟩ := hq
  exact ⟨n,⟨t,w,hn,ht,hw,hs,ha⟩⟩
structure Cut (j ω r : ℝ) : Prop where
  lo : 199998 ≤ r
  hi : r ≤ 200000
  gap : |ω-j| ≤ r-1 ∨ r+1 ≤ |ω-j|
lemma ziq (j ω : ℝ) : ∃ r : ℝ, Cut j ω r := by
  rcases le_total |ω-j| 199999 with h|h
  · exact ⟨200000,by norm_num,le_rfl,Or.inl (by linarith)⟩
  · exact ⟨199998,le_rfl,by norm_num,Or.inr (by linarith)⟩
def target (f : ℂ → ℂ) (j r ω : ℝ) := if |ω-j| ≤ r then f ω else 0
lemma Cut.pos (h : Cut j ω r) : 0 < r := by linarith [h.lo]
lemma Cut.left (h : Cut j ω r) : |(j-r)-j| = r := by
  rw [show (j-r)-j = -r by ring,abs_neg,abs_of_pos h.pos]
lemma Cut.right (h : Cut j ω r) : |(j+r)-j| = r := by
  rw [add_sub_cancel_left,abs_of_pos h.pos]
lemma Cut.dist (h : Cut j ω r) (hx : |x-j| = r) : 1 ≤ |x-ω| := by
  rcases h.gap with hi|ho
  · linarith [abs_sub_le x ω j]
  · linarith [abs_sub_le ω x j,abs_sub_comm x ω]
lemma Cut.vgl (h : Cut j ω r) (hf : zg L j f) :
    ‖target f j 200000 ω - target f j r ω‖ ≤ Real.exp (-4100*L) := by
  by_cases hi : |ω-j| ≤ r
  · rw [target,target,if_pos (hi.trans h.hi),if_pos hi,sub_self,norm_zero]
    exact Real.exp_nonneg _
  rw [target,target,if_neg hi,sub_zero]
  split_ifs with hu
  · exact hf.edge ω hu (by norm_num) (by rw [Complex.ofReal_re]; linarith [h.lo])
  rw [norm_zero]; exact Real.exp_nonneg _
lemma Cut.xbr (h : Cut j ω r) (hx : x ∈ Icc (j-r) (j+r)) : |x-j| ≤ 200000 :=
  abs_le.mpr ⟨by linarith [h.hi,hx.1],by linarith [h.hi,hx.2]⟩
lemma Cut.inside (h : Cut j ω r) (hi : |ω-j| ≤ r) : j-r < ω ∧ ω < j+r := by
  have hs : |ω-j| ≤ r-1 := h.gap.resolve_right (by linarith)
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]
lemma Cut.zfe (h : Cut j ω r) (hf : zg L j f) (hx : |x-j| = r)
    (hy : |y| ≤ 100000) : ‖f (line x y)‖ ≤ Real.exp (-4100*L) :=
  hf.edge _ (by rw [wd,hx]; exact h.hi) (by rwa [vd]) (by rw [wd,hx]; exact h.lo)
lemma xiu (hL : 1 ≤ L) (hf : zg L j f)
    (hx : |x-j| ≤ 200000) (hy : |y| ≤ 100000) (hw : |ω| ≤ 4000000*L^2) :
    ‖line x y - ω‖ ≤ 10^7*L^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hz := Complex.norm_le_abs_re_add_abs_im (line x y)
  rw [wd,vd] at hz
  have hx' : |x| ≤ |x-j| + |j| := by simpa only [sub_zero] using abs_sub_le x j 0
  nlinarith [hf.center]
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
def hor (F : ℂ → ℂ) (a b y : ℝ) := ∫ x in a..b, F (line x y)
def vert (F : ℂ → ℂ) (x l u : ℝ) := I * ∫ y in l..u, F (line x y)
def loop (F : ℂ → ℂ) (a b l u : ℝ) :=
  vert F a l u + hor F a b u - hor F a b l - vert F b l u
def vo (u : ℝ) (z : ℂ) := z + u * I
variable {a b l u x y C : ℝ} {F G : ℂ → ℂ}
lemma zcr (u x y : ℝ) : vo u (line x y) = line x (y+u) := by
  unfold vo line
  push_cast
  ring
lemma wij (u : ℝ) (z : ℂ) : (vo u z).re = z.re := by simp [vo]
lemma vih (u : ℝ) (z : ℂ) : (vo u z).im = z.im + u := by simp [vo]
lemma wip (F : ℂ → ℂ) (x l u : ℝ) :
    vert F x l u = Mellin.up (F ∘ vo u) x (u-l) := by
  simp only [vert,Mellin.up,Function.comp_apply,zcr]
  rw [intervalIntegral.integral_comp_add_right (fun t => F (line x t)),
    show -(u-l)+u = l by ring,zero_add]
lemma loop_eq (F : ℂ → ℂ) (a b l u : ℝ) :
    loop F a b l u = Mellin.loop (F ∘ vo u) a b (u-l) := by
  simp only [loop,Mellin.loop,wip,hor,Function.comp_apply,zcr,zero_add,
    show -(u-l)+u = l by ring]
lemma xes {z : ℂ} (hz : z ∈ Mellin.rect a b (u-l)) :
    (vo u z).re ∈ Icc a b ∧ (vo u z).im ∈ Icc l u := by
  rw [wij,vih]
  exact ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
lemma zbb (hab : a ≤ b) (hlu : l ≤ u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → DifferentiableAt ℂ F z) :
    loop F a b l u = 0 := by
  rw [loop_eq]
  refine Mellin.zbb hab (sub_nonneg.mpr hlu) fun z hz => ?_
  have hm := xes hz
  exact ((hd _ hm.1 hm.2).comp z
    (show DifferentiableAt ℂ (vo u) z by unfold vo; fun_prop)).differentiableWithinAt
lemma vdz (hab : a ≤ b) (h : ∀ x ∈ Icc a b, ‖F (line x y)‖ ≤ C) :
    ‖hor F a b y‖ ≤ C * (b-a) := by
  unfold hor
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le hab]
  exact fun _ hx => h _ (Ioc_subset_Icc_self hx)
lemma zdd (hlu : l ≤ u) (h : ∀ y ∈ Icc l u, ‖F (line x y)‖ ≤ C) :
    ‖vert F x l u‖ ≤ C * (u-l) := by
  rw [vert,norm_mul,Complex.norm_I,one_mul,← abs_of_nonneg (sub_nonneg.mpr hlu)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  rw [uIoc_of_le hlu]
  exact fun _ hy => h _ (Ioc_subset_Icc_self hy)
lemma zdk (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, ContinuousAt F (line x y)) :
    IntervalIntegrable (fun x => F (line x y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  exact ((hc x hx).comp (f:=fun x => line x y) (by unfold line; fun_prop)).continuousWithinAt
lemma xii {c : ℂ} (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, ContinuousAt F (line x y))
    (hg : ∀ x ∈ Icc a b, ContinuousAt G (line x y))
    (h : ∀ x ∈ Icc a b, ‖F (line x y) - c * G (line x y)‖ ≤ C) :
    ‖hor F a b y - c * hor G a b y‖ ≤ C * (b-a) := by
  unfold hor
  erw [← intervalIntegral.integral_const_mul]
  erw [← intervalIntegral.integral_sub (zdk hab hf) ((zdk hab hg).const_mul c)]
  exact vdz (F:=fun z => F z - c*G z) hab h
lemma zep (hab : a ≤ b) (hlu : l ≤ u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → DifferentiableAt ℂ F z)
    (ha : ∀ y ∈ Icc l u, ‖F (line a y)‖ ≤ C) (hb : ∀ y ∈ Icc l u, ‖F (line b y)‖ ≤ C) :
    ‖hor F a b u - hor F a b l‖ ≤ 2 * (C * (u-l)) := by
  have he := zbb hab hlu hd
  unfold loop at he
  rw [show hor F a b u - hor F a b l = vert F b l u - vert F a l u by linear_combination he]
  exact (norm_sub_le _ _).trans ((add_le_add (zdd hlu hb) (zdd hlu ha)).trans_eq
    (two_mul _).symm)
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
variable {j r ω L a b x y : ℝ} {f : ℂ → ℂ}
def cauchy (f : ℂ → ℂ) (ω : ℝ) (z : ℂ) := I * f z / (z-ω)
lemma wdt {z : ℂ} (hf : DifferentiableAt ℂ f z) (hz : z-ω ≠ 0) :
    DifferentiableAt ℂ (cauchy f ω) z :=
  (hf.const_mul I).div ((hasDerivAt_id' z).differentiableAt.sub_const _) hz
lemma whz (ha : a < ω) (hb : ω < b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ≤ 100000 → DifferentiableAt ℂ f z) :
    loop (cauchy f ω) a b (-100000) 100000 = 2*π*f ω := by
  let p := line ω (-100000)
  let F := fun z => I * f (vo 100000 z)
  let G := fun z => z-p
  have hx : a < p.re := by unfold p; rw [wd]; exact ha
  have hx' : p.re < b := by unfold p; rw [wd]; exact hb
  have hy : -((100000:ℝ) - -100000) < p.im := by unfold p; rw [vd]; norm_num
  have hy' : p.im < 0 := by unfold p; rw [vd]; norm_num
  have hF : DifferentiableOn ℂ F (Mellin.rect a b (100000 - -100000)) := by
    intro z hz
    have hm := xes (u:=100000) (l:=-100000) hz
    exact (((hd _ hm.1 (abs_le.mpr hm.2)).comp z
      (show DifferentiableAt ℂ (vo 100000) z by unfold vo; fun_prop)).const_mul I
      ).differentiableWithinAt
  have hG : DifferentiableOn ℂ G (Mellin.rect a b (100000 - -100000)) := by unfold G; fun_prop
  have hg : deriv G p = 1 := ((hasDerivAt_id' p).sub_const p).deriv
  have he := Mellin.wdi hx hx' hy hy' hF hG (sub_self _)
    (by rw [hg]; norm_num) (fun _ _ h => sub_ne_zero.mpr h)
  have hp : vo 100000 p = ω := by rw [show p = line ω (-100000) from rfl,
    zcr,neg_add_cancel,zk]
  have heq : cauchy f ω ∘ vo 100000 = fun z => F z / G z := by
    funext z
    simp only [Function.comp_apply,cauchy,F,G,p,vo,line,Complex.ofReal_neg]
    congr 1
    push_cast
    ring
  rw [loop_eq,heq,he,hg,div_one]
  unfold F
  rw [hp]
  linear_combination (-2*π*f ω) * Complex.I_sq
lemma Cut.vgr (h : Cut j ω r) (hf : zg L j f) :
    loop (cauchy f ω) (j-r) (j+r) (-100000) 100000 = 2*π*target f j r ω := by
  unfold target
  split_ifs with hi
  · exact whz (h.inside hi).1 (h.inside hi).2 fun z hx hy =>
      (hf.zs _ (h.xbr hx) hy).differentiableAt
  rw [mul_zero]
  refine zbb (by linarith [h.pos]) (by norm_num) fun z hx hy => ?_
  refine wdt (hf.zs _ (h.xbr hx) (abs_le.mpr hy)).differentiableAt
    (sub_ne_zero.mpr ?_)
  intro he
  rw [he,Complex.ofReal_re] at hx
  exact hi (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
lemma xbw (hy : |y| = 100000) (x ω : ℝ) : 1 ≤ ‖line x y - ω‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,vd,Complex.ofReal_im,sub_zero,hy]
  norm_num
lemma Cut.vat (h : Cut j ω r) (hf : zg L j f)
    (hx : |x-j| = r) :
    ‖vert (cauchy f ω) x (-100000) 100000‖ ≤ 200000 * Real.exp (-4100*L) := by
  have h₁ : 200000 * Real.exp (-4100*L) =
      Real.exp (-4100*L) * (100000 - -100000) := by ring
  rw [h₁]
  apply zdd (by norm_num)
  intro y hy
  rw [cauchy,norm_div,norm_mul,Complex.norm_I,one_mul]
  have hd : 1 ≤ ‖line x y - ω‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,wd,Complex.ofReal_re]; exact h.dist hx
  exact (div_le_self (norm_nonneg _) hd).trans (h.zfe hf hx (abs_le.mpr hy))
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
variable {j r ω L x y σ : ℝ} {f : ℂ → ℂ} {n : ℕ} {z : ℂ}
def freq (σ ω : ℝ) (z : ℂ) := I * σ * (z-ω)
def Rule.kernel (q : Rule L n) (c : ℂ) :=
  ∑ i, (q.w i : ℂ) * Complex.exp (c*q.t i)
def Rule.vt (q : Rule L n) (f : ℂ → ℂ) (σ ω : ℝ) (z : ℂ) :=
  f z * q.kernel (freq σ ω z)
lemma xis (σ ω : ℝ) (z : ℂ) : (freq σ ω z).re = -(σ*z.im) := by
  simp [freq,Complex.mul_re,Complex.mul_im]
lemma wif (hs : |σ| = 1) (ω : ℝ) (z : ℂ) : ‖freq σ ω z‖ = ‖z-ω‖ := by
  rw [freq,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,hs,one_mul,one_mul]
lemma vbo (σ ω : ℝ) (z : ℂ) (t : ℝ) :
    ‖Complex.exp (freq σ ω z * t)‖ = Real.exp (-(σ*z.im)*t) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,xis]
lemma Rule.vao (q : Rule L n) (h : 0 ≤ σ*z.im) (ω : ℝ) :
    ‖q.kernel (freq σ ω z)‖ ≤ L/10 := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) q.total.le)
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.pos i),vbo]
  exact mul_le_of_le_one_right (q.pos i) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (q.range i).1))
lemma Rule.vbs (q : Rule L n) (hf : DifferentiableAt ℂ f z) (σ ω : ℝ) :
    DifferentiableAt ℂ (q.vt f σ ω) z := by
  apply hf.mul
  unfold Rule.kernel freq
  fun_prop
lemma Rule.xdj (q : Rule L n) (h : Cut j ω r) (hf : zg L j f)
    (hx : |x-j| = r) (hy : |y| ≤ 100000) (hs : 0 ≤ σ*y) :
    ‖q.vt f σ ω (line x y)‖ ≤ Real.exp (-4100*L) * (L/10) := by
  rw [Rule.vt,norm_mul]
  exact mul_le_mul (h.zfe hf hx hy) (q.vao (by rwa [vd]) _)
    (norm_nonneg _) (Real.exp_nonneg _)
lemma wis (c : ℂ) (Y : ℝ) :
    (∫ t : ℝ in 0..Y, Complex.exp (c*t)) * c = Complex.exp (c*Y)-1 := by
  have he : Complex.exp (c*(↑(0:ℝ):ℂ)) = 1 := by simp
  erw [← intervalIntegral.integral_mul_const]
  rw [← he]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t : ℝ => Complex.exp (c*t)) (fun x _ => ?_) ?_
  · simpa only [mul_one] using ((Mellin.zai x).const_mul c).cexp
  · exact (show Continuous (fun t : ℝ => Complex.exp (c*t) * c) from by fun_prop).intervalIntegrable _ _
lemma whk (hz : z-ω ≠ 0) (σ Y : ℝ) :
    I/(z-ω) - σ*(∫ t : ℝ in 0..Y, Complex.exp (freq σ ω z*t)) =
      I * Complex.exp (freq σ ω z*Y)/(z-ω) := by
  have he := wis (freq σ ω z) Y
  generalize (∫ t : ℝ in 0..Y, Complex.exp (freq σ ω z*t)) = u at *
  generalize Complex.exp (freq σ ω z*Y) = v at *
  unfold freq at he
  field_simp
  linear_combination I * he - (u*σ*(z-ω)) * Complex.I_sq
lemma Rule.whl (q : Rule L n) (hs : |σ| = 1) (hy : σ*z.im = 100000)
    (hl : 1 ≤ ‖z-ω‖) (hu : ‖z-ω‖ ≤ 10^7*L^2) :
    ‖I/(z-ω) - σ * q.kernel (freq σ ω z)‖ ≤ 2 * Real.exp (-10000*L) := by
  have hn := norm_pos_iff.mp (one_pos.trans_le hl)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((σ:ℂ) * ∫ t : ℝ in 0..L/10, Complex.exp (freq σ ω z*t)) _).trans ?_
  rw [two_mul,whk hn,norm_div,norm_mul,Complex.norm_I,one_mul,vbo,hy,
    show -(100000:ℝ)*(L/10) = -10000*L by ring,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,hs,one_mul]
  exact add_le_add (div_le_self (Real.exp_nonneg _) hl)
    (q.approx _ (by rw [wif hs]; exact hu))
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
variable {j r ω L x y σ a b l u : ℝ} {f : ℂ → ℂ} {n : ℕ}
lemma Rule.zbu (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2)
    (hs : |σ| = 1) (hy : |y| = 100000) (ht : σ*y = 100000) :
    ‖hor (cauchy f ω) (j-r) (j+r) y - σ * hor (q.vt f σ ω) (j-r) (j+r) y‖ ≤
      800000 * Real.exp (-6700*L) := by
  have hd (x : ℝ) (hx : x ∈ Icc (j-r) (j+r)) : DifferentiableAt ℂ f (line x y) :=
    (hf.zs _ (by rw [wd]; exact h.xbr hx) (by rw [vd]; exact hy.le)).differentiableAt
  refine (xii (C:=Real.exp (3300*L) * (2*Real.exp (-10000*L)))
    (by linarith [h.pos]) (fun x hx => (wdt (hd x hx)
      (norm_pos_iff.mp (one_pos.trans_le (xbw hy x ω)))).continuousAt)
    (fun x hx => (q.vbs (hd x hx) _ _).continuousAt) ?_).trans ?_
  rotate_left
  · have he : Real.exp (3300*L) * (2*Real.exp (-10000*L)) = 2 * Real.exp (-6700*L) := by
      rw [mul_left_comm,← Real.exp_add,show 3300*L + -10000*L = -6700*L by ring]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right h.hi (Real.exp_nonneg (-6700*L))]
  intro x hx
  have hb := hf.rect (line x y) (by rw [wd]; exact h.xbr hx)
    (by rw [vd]; exact hy.le)
  have hp := q.whl hs (z:=line x y) (by rwa [vd]) (xbw hy x ω)
    (xiu hL hf (h.xbr hx) hy.le hw)
  rw [cauchy,Rule.vt,show I * f (line x y) / (line x y-ω) -
      σ * (f (line x y) * q.kernel (freq σ ω (line x y))) =
    f (line x y) * (I/(line x y-ω) - σ*q.kernel (freq σ ω (line x y))) by ring,norm_mul]
  exact mul_le_mul hb hp (norm_nonneg _) (Real.exp_nonneg _)
def war (L : ℝ) := Real.exp (-4100*L) * (L/10)
lemma Rule.move (q : Rule L n) (h : Cut j ω r) (hf : zg L j f)
    (hlu : l ≤ u) (hv : u-l = 100000)
    (hy : ∀ y ∈ Icc l u, |y| ≤ 100000) (ht : ∀ y ∈ Icc l u, 0 ≤ σ*y) :
    ‖hor (q.vt f σ ω) (j-r) (j+r) u - hor (q.vt f σ ω) (j-r) (j+r) l‖ ≤
      200000 * war L := by
  have hd (z : ℂ) (hx : z.re ∈ Icc (j-r) (j+r)) (hz : z.im ∈ Icc l u) :
      DifferentiableAt ℂ (q.vt f σ ω) z :=
    q.vbs (hf.zs z (h.xbr hx) (hy _ hz)).differentiableAt _ _
  refine (zep (by linarith [h.pos]) hlu hd
    (fun t h' => q.xdj h hf h.left (hy t h') (ht t h'))
    (fun t h' => q.xdj h hf h.right (hy t h') (ht t h'))).trans_eq ?_
  rw [hv,war]
  ring
lemma Rule.vdy (q : Rule L n) (hf : zg L j f) (σ ω : ℝ)
    (ha : j-200000 ≤ a) (hab : a ≤ b) (hb : b ≤ j+200000) :
    IntervalIntegrable (fun x => q.vt f σ ω (line x 0)) volume a b := by
  refine zdk hab fun x hx => (q.vbs
    (hf.zs _ ?_ ?_).differentiableAt _ _).continuousAt
  · rw [wd]
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · rw [vd]; norm_num
lemma Rule.zfl (q : Rule L n) (hf : zg L j f) (σ ω : ℝ)
    (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, |x-j| ≤ 200000 ∧ 199998 ≤ |x-j|) :
    ‖hor (q.vt f σ ω) a b 0‖ ≤ war L * (b-a) := by
  apply vdz hab
  intro x hx
  have he := hf.edge (line x 0) (by rw [wd]; exact (hc x hx).1)
    (by rw [vd]; norm_num) (by rw [wd]; exact (hc x hx).2)
  rw [Rule.vt,norm_mul]
  exact mul_le_mul he (q.vao (by rw [vd,mul_zero]) _) (norm_nonneg _)
    (Real.exp_nonneg _)
lemma Rule.extend (q : Rule L n) (hL : 1 ≤ L) (h : Cut j ω r) (hf : zg L j f) (σ : ℝ) :
    ‖hor (q.vt f σ ω) (j-r) (j+r) 0 - hor (q.vt f σ ω) (j-200000) (j+200000) 0‖ ≤
      4 * war L := by
  have ha : j-200000 ≤ j-r := by linarith [h.hi]
  have hb : j-r ≤ j+r := by linarith [h.pos]
  have hc : j+r ≤ j+200000 := by linarith [h.hi]
  have hl := q.vdy hf σ ω le_rfl ha (hb.trans hc)
  have hm := q.vdy hf σ ω ha hb hc
  have hr := q.vdy hf σ ω (ha.trans hb) hc le_rfl
  have h₁ := q.zfl hf σ ω ha (by
    intro x hx
    rw [abs_of_nonpos (by linarith [hx.2,h.pos] : x-j ≤ 0)]
    constructor <;> linarith [hx.1,hx.2,h.lo])
  have h₂ := q.zfl hf σ ω hc (by
    intro x hx
    rw [abs_of_nonneg (by linarith [hx.1,h.pos] : 0 ≤ x-j)]
    constructor <;> linarith [hx.1,hx.2,h.lo])
  unfold hor at *
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl.trans hm) hr,
    ← intervalIntegral.integral_add_adjacent_intervals hl hm,
    show ∀ a b c : ℂ, b-(a+b+c) = -(a+c) by intros; ring,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have he : 0 ≤ war L := mul_nonneg (Real.exp_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h.lo he]
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
variable {j r ω L σ : ℝ} {f : ℂ → ℂ} {n : ℕ}
def Rule.mid (q : Rule L n) (f : ℂ → ℂ) (j σ ω : ℝ) :=
  hor (q.vt f σ ω) (j-200000) (j+200000) 0
def xas (L : ℝ) := 800000*Real.exp (-6700*L) + 200000*war L + 4*war L
lemma Rule.upper (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖hor (cauchy f ω) (j-r) (j+r) 100000 - q.mid f j 1 ω‖ ≤ xas L := by
  have he := q.zbu hL h hf hw (σ:=1) (y:=100000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.ofReal_one,one_mul] at he
  have hm := q.move h hf (σ:=1) (l:=0) (u:=100000) (by norm_num) (by norm_num)
    (fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2) (fun y hy => by rw [one_mul]; exact hy.1)
  rw [xas,add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hm (q.extend hL h hf 1))))
lemma Rule.lower (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖-hor (cauchy f ω) (j-r) (j+r) (-100000) - q.mid f j (-1) ω‖ ≤ xas L := by
  have he := q.zbu hL h hf hw (σ:=-1) (y:=-100000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    show ∀ a b : ℂ, a - -b = -(-a-b) by intros; ring,norm_neg] at he
  have hm := q.move h hf (σ:=-1) (l:=-100000) (u:=0) (by norm_num) (by norm_num)
    (fun y hy => by rw [abs_of_nonpos hy.2]; linarith [hy.1]) (fun y hy => by linarith [hy.2])
  rw [norm_sub_rev] at hm
  rw [xas,add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hm (q.extend hL h hf (-1)))))
lemma Rule.vgw (q : Rule L n) (hL : 1 ≤ L)
    (h : Cut j ω r) (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖2*π*target f j r ω - (q.mid f j 1 ω + q.mid f j (-1) ω)‖ ≤
      400000*Real.exp (-4100*L) + 2*xas L := by
  rw [← h.vgr hf,loop]
  rw [show ∀ a b c d e g : ℂ, a+b-c-d-(e+g) = (a-d)+((b-e)+(-c-g)) by intros; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ((add_le_add (h.vat hf h.left)
      (h.vat hf h.right)).trans_eq ?_)
    ring
  · rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (q.upper hL h hf hw) (q.lower hL h hf hw))
def normalizer : ℂ := (2*π)⁻¹
lemma xcc : ‖normalizer‖ ≤ 1 := by
  rw [normalizer,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
lemma veh (a b : ℂ) : ‖a - normalizer*b‖ ≤ ‖2*π*a - b‖ := by
  have hn : (2:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have he : a-normalizer*b = normalizer*(2*π*a-b) := by
    rw [mul_sub,← mul_assoc normalizer,normalizer,inv_mul_cancel₀ hn,one_mul]
  rw [he,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) xcc
lemma Rule.xgp (q : Rule L n) (hL : 1 ≤ L)
    (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖target f j 200000 ω - normalizer*(q.mid f j 1 ω + q.mid f j (-1) ω)‖ ≤
      Real.exp (-4100*L) + (400000*Real.exp (-4100*L) + 2*xas L) := by
  obtain ⟨r,h⟩ := ziq j ω
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h.vgl hf)
    ((veh _ _).trans (q.vgw hL h hf hw)))
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse.Local
open Complex (I)
open MMSE.Inverse.Mellin (line wd vd zk)
variable {j L : ℝ} {f : ℂ → ℂ} {n : ℕ}
def mode (f : ℂ → ℂ) (σ t : ℝ) (z : ℂ) :=
  f z * Complex.exp (freq σ 0 z * t)
lemma vii (hf : zg L j f) (σ t : ℝ) :
    IntervalIntegrable (fun x => mode f σ t (line x 0)) volume (j-200000) (j+200000) := by
  refine zdk (by linarith) ?_
  intro x hx
  have hc := (hf.zs (line x 0)
    (by rw [wd]; exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (by rw [vd]; norm_num)).continuousAt
  exact hc.mul (show ContinuousAt (fun z => Complex.exp (freq σ 0 z * t)) (line x 0)
    by unfold freq; fun_prop)
lemma xhn (hf : zg L j f) (σ t : ℝ) :
    ‖hor (mode f σ t) (j-200000) (j+200000) 0‖ ≤ Real.exp (-(97/100)*L)*400000 := by
  have he : (j+200000)-(j-200000) = 400000 := by ring
  rw [← he]
  apply vdz (by linarith)
  intro x hx
  rw [mode,norm_mul,vbo,vd,mul_zero,neg_zero,zero_mul,Real.exp_zero,mul_one,zk]
  exact hf.real x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
namespace Rule
variable (q : Rule L n)
def node (σ : ℝ) (i : Fin n) := σ*q.t i
def weight (f : ℂ → ℂ) (j σ : ℝ) (i : Fin n) :=
  normalizer * ((q.w i : ℂ) * hor (mode f σ (q.t i)) (j-200000) (j+200000) 0)
lemma weh {σ : ℝ} (hs : |σ| = 1) (i : Fin n) : |q.node σ i| ≤ L/10 := by
  rw [node,abs_mul,hs,one_mul,abs_of_nonneg (q.range i).1]
  exact (q.range i).2
lemma xac (hf : zg L j f) (σ : ℝ) :
    (∑ i, ‖q.weight f j σ i‖) ≤ L/10 * (Real.exp (-(97/100)*L)*400000) := by
  rw [← q.total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [weight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.pos i)]
  exact (mul_le_of_le_one_left (by have := q.pos i; positivity) xcc).trans
    (mul_le_mul_of_nonneg_left (xhn hf _ _) (q.pos i))
lemma whf (f : ℂ → ℂ) (σ ω : ℝ) (z : ℂ) :
    q.vt f σ ω z =
      ∑ i, (q.w i : ℂ) * (mode f σ (q.t i) z * Complex.exp (-I*q.node σ i*ω)) := by
  rw [vt,kernel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : freq σ ω z * q.t i = freq σ 0 z * q.t i + (-I*q.node σ i*ω) := by
    unfold freq node
    push_cast
    ring
  rw [he,Complex.exp_add,mode]
  ring
lemma wig (hf : zg L j f) (σ ω : ℝ) :
    normalizer * q.mid f j σ ω =
      ∑ i, q.weight f j σ i * Complex.exp (-I*q.node σ i*ω) := by
  unfold mid hor
  simp_rw [q.whf]
  rw [intervalIntegral.integral_finset_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    erw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    unfold weight hor
    simp only [mul_assoc]
  · exact fun i _ => ((vii hf σ (q.t i)).mul_const _).const_mul _
def nodes := Fin.append (q.node 1) (q.node (-1))
def weights (f : ℂ → ℂ) (j : ℝ) :=
  Fin.append (q.weight f j 1) (q.weight f j (-1))
lemma vaw (i : Fin (n+n)) : |q.nodes i| ≤ L/10 := by
  refine Fin.addCases ?_ ?_ i
  · intro a
    rw [nodes,Fin.append_left]
    exact q.weh (by norm_num) _
  · intro a
    rw [nodes,Fin.append_right]
    exact q.weh (by norm_num) _
lemma vfn (hf : zg L j f) :
    (∑ i, ‖q.weights f j i‖) ≤ 80000*L * Real.exp (-(97/100)*L) := by
  rw [Fin.sum_univ_add]
  simp only [weights,Fin.append_left,Fin.append_right]
  exact (add_le_add (q.xac hf 1) (q.xac hf (-1))).trans_eq (by ring)
lemma sum_eq (hf : zg L j f) (ω : ℝ) :
    (∑ i, q.weights f j i * Complex.exp (-I*q.nodes i*ω)) =
      normalizer * (q.mid f j 1 ω + q.mid f j (-1) ω) := by
  rw [Fin.sum_univ_add,mul_add,q.wig hf,q.wig hf]
  simp only [weights,nodes,Fin.append_left,Fin.append_right]
end Rule
end MMSE.Inverse.Local
end
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real Interval Complex
namespace MMSE.Inverse
open Complex (I)
namespace Local
variable {j ω L : ℝ} {f : ℂ → ℂ} {n : ℕ}
lemma whw (hL : 10^11 ≤ L) : 3000000*L ≤ Real.exp (2/100*L) := by
  have hp : 0 < L := by linarith
  have he : L/100 ≤ Real.exp (L/100) := by linarith [Real.add_one_le_exp (L/100)]
  rw [show 2/100*L = L/100 + L/100 by ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul he he (by positivity) (Real.exp_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right hL hp.le]
lemma Rule.count (q : Rule L n) (hL : 10^11 ≤ L) : ((n+n:ℕ):ℝ) ≤ Real.exp (L/1000) := by
  have ht : 2 ≤ Real.exp (L/2000) := by linarith [Real.add_one_le_exp (L/2000)]
  rw [Nat.cast_add,← two_mul,show L/1000 = L/2000+L/2000 by ring,Real.exp_add]
  exact mul_le_mul ht q.size (by positivity) (Real.exp_nonneg _)
lemma Rule.mass (q : Rule L n) (hL : 10^11 ≤ L) (hf : zg L j f) :
    (∑ i, ‖q.weights f j i‖) ≤ Real.exp (-(95/100)*L) := by
  refine (q.vfn hf).trans ?_
  rw [show -(95/100)*L = 2/100*L + -(97/100)*L by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [whw hL]) (Real.exp_nonneg _)
lemma vhq (hL : 10^11 ≤ L) :
    Real.exp (-4100*L) + (400000*Real.exp (-4100*L) + 2*xas L) ≤
      Real.exp (-3000*L) := by
  have hl : 1 ≤ L := by linarith
  have he : Real.exp (-6700*L) ≤ Real.exp (-4100*L) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 3000000*L * Real.exp (-4100*L) := by
      unfold xas war
      linarith [Real.exp_nonneg (-4100*L),mul_le_mul_of_nonneg_right hl (Real.exp_nonneg (-4100*L))]
    _ ≤ Real.exp (2/100*L) * Real.exp (-4100*L) :=
      mul_le_mul_of_nonneg_right (whw hL) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith
lemma Rule.error (q : Rule L n) (hL : 10^11 ≤ L)
    (hf : zg L j f) (hw : |ω| ≤ 4000000*L^2) :
    ‖target f j 200000 ω - ∑ i, q.weights f j i * Complex.exp (-I*q.nodes i*ω)‖ ≤
      Real.exp (-3000*L) := by
  rw [q.sum_eq hf]
  exact (q.xgp (by linarith) hf hw).trans (vhq hL)
end Local
theorem xcl {L : ℝ} (hL : 10^11 ≤ L) (hq : zaq L) :
    wbj L := by
  obtain ⟨n,⟨q⟩⟩ := Local.vim hq
  intro j f hf
  exact ⟨n+n,q.nodes,q.weights f j,q.count hL,q.vaw,q.mass hL hf,
    fun _ hw => q.error hL hf hw⟩
theorem zgo : ∀ᶠ L : ℝ in atTop, zaq L → wbj L :=
  (eventually_ge_atTop _).mono fun _ hL => xcl hL
end MMSE.Inverse
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace LatticeCloud
variable {P Q : za} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}
def zm (m : ℕ) : Finset ℝ := (nodes m).erase 0
lemma vbb (m : ℕ) : -1 ∈ zm m :=
  Finset.mem_erase.mpr ⟨by norm_num,vfg m⟩
lemma xby (hm : 2 ≤ m) : 1 ∈ zm m :=
  Finset.mem_erase.mpr ⟨one_ne_zero,xhx hm⟩
lemma wbp (m : ℕ) : (0:ℝ) ∉ zm m := Finset.notMem_erase _ _
lemma wbb (h : x ∈ zm m) : x ∈ nodes m := Finset.mem_of_mem_erase h
lemma xeb (h : x ∈ zm m) :
    x = 1 ∨ x = -1 ∨ 2 ≤ |x| := by
  obtain ⟨hn,hx⟩ := Finset.mem_erase.mp h
  obtain ⟨j,_,rfl⟩ := wcb hx
  rcases le_or_gt j 2 with hj|hj
  · interval_cases j <;> first | (norm_num [node] at hn; done) | (norm_num [node]; done) | (exfalso; norm_num [node] at hn)
  have h3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  right
  right
  unfold node
  linarith only [h3,le_abs_self (-1+(j:ℝ))]
def vam (m : ℕ) : ℝ := ((zm m).card:ℝ)⁻¹
lemma wat (m : ℕ) : 0 < vam m := by
  have h : 0 < (zm m).card := Finset.card_pos.mpr ⟨_,vbb m⟩
  unfold vam
  positivity
def zd (m : ℕ) : za where
  S := zm m
  w := fun x => if x ∈ zm m then vam m else 0
  nonempty := ⟨_,vbb m⟩
  pos := by
    intro x hx
    rw [if_pos hx]
    exact wat m
  off := fun _ hx => if_neg hx
lemma zy (hx : x ∈ (zd m).S) : (zd m).w x = vam m :=
  if_pos hx
lemma zcl (m : ℕ) : (zd m).total = 1 := by
  have h : (zd m).total = ∑ _x ∈ (zd m).S, vam m :=
    Finset.sum_congr rfl (fun _ hx => zy hx)
  rw [h,Finset.sum_const,nsmul_eq_mul]
  have hp : 0 < ((zm m).card:ℝ) := inv_pos.mp (wat m)
  exact mul_inv_cancel₀ hp.ne'
lemma vei (m : ℕ) : (zd m).zh 1 :=
  fun _ hx _ hy hn => zfk (wbb hx) (wbb hy) hn
lemma xd (hm : 2 ≤ m) (N : ℝ) : 0 < tiny (zd m) N := by
  unfold tiny
  exact mul_pos (mul_pos (by norm_num) ((zd m).pos _ (xby hm))) (Real.exp_pos _)
def vau (hm : 2 ≤ m) (N : ℝ) : za where
  S := insert 0 (zd m).S
  w := fun x => (zd m).w x + if x = 0 then tiny (zd m) N else 0
  nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  pos := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · rw [h,if_pos rfl,(zd m).off 0 (wbp m),zero_add]
      exact xd hm N
    rw [if_neg (Finset.mem_erase.mp h).1,add_zero]
    exact (zd m).pos x h
  off := by
    intro x hx
    obtain ⟨hn,h⟩ := not_or.mp (mt Finset.mem_insert.mpr hx)
    rw [(zd m).off x h,if_neg hn,add_zero]
lemma xgg (hm : 2 ≤ m) (N : ℝ) : (vau hm N).S = nodes m :=
  Finset.insert_erase (vho (by omega))
lemma xcy (hm : 2 ≤ m) (N : ℝ) :
    (vau hm N).total = 1 + tiny (zd m) N := by
  rw [za.total]
  change (∑ x ∈ insert (0:ℝ) (zd m).S, (vau hm N).w x) = _
  have hn : (0:ℝ) ∉ (zd m).S := wbp m
  rw [Finset.sum_insert hn]
  have hs : ∑ x ∈ (zd m).S, (vau hm N).w x = (zd m).total := by
    refine Finset.sum_congr rfl fun x hx => ?_
    change (zd m).w x + (if x = 0 then tiny (zd m) N else 0) = _
    rw [if_neg (Finset.mem_erase.mp hx).1,add_zero]
  rw [hs,zcl]
  change (zd m).w 0 + (if (0:ℝ) = 0 then tiny (zd m) N else 0) + 1 = _
  rw [(zd m).off 0 hn,if_pos rfl,zero_add,add_comm]
end LatticeCloud
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
namespace LatticeCloud
variable {P Q : za} {m n j k : ℕ} {a b d τ x y : ℝ} {v : ℝ → ℝ}
def zq (m : ℕ) (x : ℝ) :=
  (if x = 0 then 1 else 0) - delta m x / delta m 0
lemma vcp (hm : 1 ≤ m) : vez (zd m) (zq m) := by
  intro x hx
  by_cases hz : x = 0
  · rw [hz,zq,if_pos rfl,div_self (wih hm),sub_self]
  have hn : x ∉ nodes m := fun h => hx (Finset.mem_erase.mpr ⟨hz,h⟩)
  rw [zq,if_neg hz,show delta m x = 0 from if_neg hn,zero_div,sub_self]
def xag (m : ℕ) (N : ℝ) :=
  vai (zd m) (zq m) (tiny (zd m) N)
lemma xbz (hm : 2 ≤ m) :
    ∀ᶠ N : ℝ in atTop, vew (zd m) (zq m) (tiny (zd m) N)
      (vam m) := by
  have h : Tendsto (fun N : ℝ => tiny (zd m) N * waa (zd m) (zq m))
      atTop (𝓝 0) := by
    have h₁ := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [Function.comp_def,tiny] using
      (h₁.const_mul (2*(zd m).w 1)).mul_const (waa (zd m) (zq m))
  filter_upwards [h.eventually (ge_mem_nhds (half_pos (wat m)))] with N hN
  exact whe (vcp (by omega)) (wat m)
    (fun _ hx => (zy hx).ge) (xd hm N) hN
lemma zcp (hm : 2 ≤ m) {N : ℝ}
    (h : vew (zd m) (zq m) (tiny (zd m) N) (vam m)) :
    (vau hm N).we (xag m N) 0 (m+1) m := by
  refine vct (τ:=tiny (zd m) N / delta m 0) (xgg hm N).subset
    ?_ fun x => ?_
  · rw [xag,zar]
    exact fun _ hx => wbb hx
  rw [xag,h.weight,zq]
  change (zd m).w x + (if x = 0 then tiny (zd m) N else 0) - _ = _
  split <;> ring
def xgv (hm : 2 ≤ m) : Pattern m (m+1) where
  base := zd m
  v := zq m
  left := vau hm
  right := xag m
  radius := by simp
  unit := zcl m
  wek := vei m
  pos := xby hm
  neg := vbb m
  pair := (zy (vbb m)).trans (zy (xby hm)).symm
  wew := fun _ hx => xeb hx
  bound := fun _ hx => vaw (wbb hx)
  change := by
    filter_upwards [xbz hm] with N hN
    have h := zcp hm hN
    exact ⟨rfl,zar _ _ _,fun _ => rfl,hN.weight,xcy hm N,
      (xcs (by omega) h).symm.trans (xcy hm N),h⟩
end LatticeCloud
theorem vev (m : ℕ) (hm : 2 ≤ m) : ∃ d : ℝ, Nonempty (Pattern m d) :=
  ⟨m+1,⟨LatticeCloud.xgv hm⟩⟩
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
theorem vcv {d : ℝ} (p : Pattern 1000000 d) : wcf Small 1000000 d :=
  wcm p (p.wfs (by
    filter_upwards [zgo,xea] with L ha hq
    exact ha hq) p.wfb p.vcz vfa p.wgt) p.vcz
theorem wdm :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∀ s > 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨d,⟨p⟩⟩ := vev 1000000 (by norm_num)
  exact waq (by norm_num) wdn inversion (vcv p)
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {μ ν : Measure ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def wm (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map (fun x => x-a)
instance xit (a : ℝ) : IsProbabilityMeasure (wm μ a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)
lemma zbe (hi : Integrable (fun x : ℝ => x^2) μ) (a : ℝ) :
    Integrable (fun x : ℝ => x^2) (wm μ a) := by
  rw [wm,integrable_map_measure (by fun_prop) (by fun_prop)]
  have hh := (second hi).sub (memLp_const a)
  exact (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
lemma vcu (hi : Integrable (fun x : ℝ => x^2) μ) :
    (∫ x, x ∂wm μ (∫ x, x ∂μ)) = 0 := by
  have hx := (second hi).integrable (by norm_num)
  rw [wm,integral_map (by fun_prop) (by fun_prop),integral_sub hx (integrable_const _)]
  simp
lemma vcr (μ : Measure ℝ) (a s y v : ℝ) :
    MMSE.cost (wm μ a) s (y-√s*a) (v-a) = MMSE.cost μ s y v := by
  have hk : Measurable (fun x : ℝ => K s x (y-√s*a)*(x-(v-a))^2) := by
    simp only [K_eq]
    fun_prop
  rw [MMSE.cost,MMSE.cost,wm,integral_map (by fun_prop)
    hk.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [K_eq,K_eq,show y-√s*a-√s*(x-a) = y-√s*x by ring,sub_sub_sub_cancel_right]
lemma zcs (hi : Integrable (fun x : ℝ => x^2) μ) (a s : ℝ) :
    mmse (wm μ a) s = mmse μ s := by
  rw [mmse,mmse,←integral_sub_right_eq_self _ (√s*a)]
  apply integral_congr_ae
  filter_upwards with y
  apply le_antisymm
  · exact (minimum (zbe hi a) _ _ (average μ s y-a)).trans_eq
      (vcr μ a s y _)
  · let v := average (wm μ a) s (y-√s*a)
    have h := minimum hi s y (v+a)
    rw [←vcr μ a,add_sub_cancel_right] at h
    exact h
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma zfn {a b : ℝ} (hc : vw (wm μ a) (wm ν b)) :
    vw μ ν := by
  obtain ⟨c,r,hr,h⟩ := hc
  refine ⟨c+b-r*a,r,hr,?_⟩
  unfold wm at h
  have h' := congrArg (Measure.map (fun y : ℝ => y+b)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'
  rw [show (fun y : ℝ => y+b) ∘ (fun x => x-b) = id by funext x; simp,Measure.map_id] at h'
  rw [h']
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring
omit [IsProbabilityMeasure μ] in
lemma zbs {A : Set ℝ} (hA : A.Countable) (ha : μ Aᶜ = 0) (a : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ wm μ a Bᶜ = 0 := by
  let f := fun x : ℝ => x-a
  refine ⟨f '' A,hA.image f,?_⟩
  rw [wm,Measure.map_apply (by fun_prop) (hA.image f).measurableSet.compl]
  exact measure_mono_null (fun x h hx => h (mem_image_of_mem f hx)) ha
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
lemma zn {f : ℝ → ℝ} (hf : Integrable f μ) (y : ℝ) :
    Continuous (fun s => ∫ x, K s x y * f x ∂μ) := by
  apply continuous_of_dominated (bound:=fun x => (√(2*π))⁻¹ * ‖f x‖)
    (fun s => (xab hf s y).aestronglyMeasurable)
  · intro s
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (vcd _ _ _)]
    exact mul_le_mul_of_nonneg_right (K_le _ _ _) (norm_nonneg _)
  · exact hf.norm.const_mul _
  · filter_upwards with x
    simp only [K_eq]
    fun_prop
lemma xcb (hi : Integrable (fun x : ℝ => x^2) μ) (y : ℝ) :
    Continuous (fun s => risk μ s y) := by
  have h0 : Continuous (fun s => ∫ x, K s x y ∂μ) := by
    simpa only [mul_one] using zn (integrable_const (μ:=μ) (1:ℝ)) y
  have ha : Continuous (fun s => average μ s y) :=
    (zn ((second hi).integrable (by norm_num)) y).div h0
      (fun s => (xav μ s y).2.ne')
  have h (s : ℝ) : risk μ s y = (∫ x, K s x y * x^2 ∂μ) -
      (∫ x, K s x y ∂μ) * (average μ s y)^2 := by
    simpa only [MMSE.cost,sub_zero] using
      (eq_sub_of_add_eq (wbz hi s y 0).symm)
  simp_rw [h]
  exact (zn hi y).sub (h0.mul (ha.pow 2))
lemma vcm (hi : Integrable (fun x : ℝ => x^2) μ) (s : ℝ) :
    Integrable (fun y => ∫ x, K s x y*x^2 ∂μ) ∧
    (∫ y, ∫ x, K s x y*x^2 ∂μ) = ∫ x, x^2 ∂μ := by
  let F : ℝ × ℝ → ℝ := fun z => z.1^2
  have hf : Measurable F := by unfold F; fun_prop
  have hj : Integrable (wce s F) (μ.prod vak) := hi.comp_fst _
  refine ⟨((zbo hf s).mp hj).integral_prod_right,(wfh hf hj).symm.trans ?_⟩
  change (∫ z : ℝ × ℝ, z.1^2 ∂μ.prod vak) = _
  rw [integral_fun_fst (fun x : ℝ => x^2)]
  simp
lemma wej {F : ℝ → ℝ → ℝ} (hi : ∀ s, Integrable (F s))
    (hn : ∀ s y, 0 ≤ F s y) (hc : ∀ y, Continuous (fun s => F s y)) (a : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, g s ≤ ∫ y, F s y) ∧ g a = ∫ y, F a y := by
  refine ⟨fun s => ∫ y, min (F s y) (F a y),?_,fun s =>
    integral_mono ((hi s).inf (hi a)) (hi s) (fun y => min_le_left _ _),by simp⟩
  apply continuous_of_dominated (bound:=F a)
    (fun s => ((hi s).inf (hi a)).aestronglyMeasurable) _ (hi a)
  · filter_upwards with y
    exact (hc y).min continuous_const
  · intro s
    filter_upwards with y
    change ‖min (F s y) (F a y)‖ ≤ F a y
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn s y) (hn a y))]
    exact min_le_right _ _
lemma zce (hi : Integrable (fun x : ℝ => x^2) μ) : Continuous (mmse μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  let G : ℝ → ℝ → ℝ := fun s y => (∫ x, K s x y*x^2 ∂μ) - risk μ s y
  have gi (s : ℝ) : Integrable (G s) := (vcm hi s).1.sub (wcq hi s)
  have gn (s y : ℝ) : 0 ≤ G s y := sub_nonneg.mpr
    (by simpa only [MMSE.cost,sub_zero] using minimum hi s y 0)
  have gc (y : ℝ) : Continuous (fun s => G s y) :=
    (zn hi y).sub (xcb hi y)
  have ge (s : ℝ) : (∫ y, G s y) = (∫ x, x^2 ∂μ) - mmse μ s := by
    unfold G
    rw [integral_sub (vcm hi s).1 (wcq hi s),(vcm hi s).2]
    rfl
  obtain ⟨g,gm,gle,ga⟩ := wej gi gn gc a
  obtain ⟨f,fm,fle,fa⟩ := wej (wcq hi) (xgt μ) (xcb hi) a
  have hu : Continuous (fun s => (∫ x, x^2 ∂μ) - g s) := continuous_const.sub gm
  have h₁ := fm.tendsto a
  have h₂ := hu.tendsto a
  rw [fa] at h₁
  simp only [ga,ge,sub_sub_cancel] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ fle fun s =>
    le_sub_comm.mp (le_trans (gle s) (ge s).le)
lemma wio {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : ℝ => x^2) μ) (hj : Integrable (fun x : ℝ => x^2) ν)
    (he : ∀ s > 0, mmse μ s = mmse ν s) :
    ∀ s ≥ 0, mmse μ s = mmse ν s := by
  intro s hs
  have ht : s ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact hs
  exact (closure_minimal (fun u hu => he u hu)
    (isClosed_eq (zce hi) (zce hj))) ht
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
lemma xau (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : (∫ x, x ∂μ) = 0) :
    mmse μ 0 = ∫ x, x^2 ∂μ := by
  have hk (x y : ℝ) : K 0 x y = K 0 0 y := by simp [K_eq]
  have hv (y : ℝ) : average μ 0 y = 0 := by
    simp only [average,hk]
    rw [integral_const_mul _ (fun x : ℝ => x),hm,mul_zero,zero_div]
  simp only [mmse,risk,MMSE.cost,hv,hk,sub_zero,integral_const_mul,integral_mul_const,
    vhl,one_mul]
def vy (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map (fun x => a*x)
instance viw (a : ℝ) : IsProbabilityMeasure (vy μ a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)
omit [IsProbabilityMeasure μ] in
lemma vbk (hm : (∫ x, x ∂μ) = 0) (a : ℝ) :
    (∫ x, x ∂vy μ a) = 0 := by
  rw [vy,integral_map (by fun_prop) (by fun_prop),integral_const_mul,hm,mul_zero]
omit [IsProbabilityMeasure μ] in
lemma xbp (hi : Integrable (fun x : ℝ => x^2) μ) (a : ℝ) :
    Integrable (fun x : ℝ => x^2) (vy μ a) := by
  rw [vy,integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def,mul_pow] using hi.const_mul (a^2)
lemma zdp (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (s y v : ℝ) :
    MMSE.cost (vy μ a) s y (a*v) = a^2 * MMSE.cost μ (a^2*s) y v := by
  have hk : Measurable (fun x : ℝ => K s x y*(x-a*v)^2) := by
    simp only [K_eq]
    fun_prop
  rw [MMSE.cost,MMSE.cost,vy,integral_map (by fun_prop) hk.aestronglyMeasurable,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [K_eq,K_eq,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le,
    show √s*(a*x)=a*√s*x by ring,←mul_sub,mul_pow]
  ring
lemma vbj (hi : Integrable (fun x : ℝ => x^2) μ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    mmse (vy μ a) s = a^2 * mmse μ (a^2*s) := by
  rw [mmse,mmse,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  apply le_antisymm
  · exact (minimum (xbp hi a) _ _ (a*average μ (a^2*s) y)).trans_eq
      (zdp μ ha s y _)
  · let v := average (vy μ a) s y
    have h := mul_le_mul_of_nonneg_left (minimum hi (a^2*s) y (v/a)) (sq_nonneg a)
    rw [←zdp μ ha,mul_div_cancel₀ _ ha.ne'] at h
    exact h
lemma zero_mass (hi : Integrable (fun x : ℝ => x^2) μ) (hz : (∫ x, x^2 ∂μ) = 0) :
    μ = Measure.dirac 0 := by
  have h : (fun x : ℝ => x) =ᵐ[μ] (fun _ => (0:ℝ)) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) hi).mp hz]
      with x hx using sq_eq_zero_iff.mp hx
  simpa only [Measure.map_id',Measure.map_const,measure_univ,one_smul] using Measure.map_congr h
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma zgy {a : ℝ} (ha : 0 < a) (hc : vw (vy μ a) (vy ν a)) :
    vw μ ν := by
  obtain ⟨c,r,hr,h⟩ := hc
  refine ⟨c/a,r,hr,?_⟩
  unfold vy at h
  have h' := congrArg (Measure.map (fun y : ℝ => y/a)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h'
  rw [show (fun y : ℝ => y/a) ∘ (fun x => a*x) = id by
    funext x
    exact mul_div_cancel_left₀ x ha.ne',Measure.map_id] at h'
  rw [h']
  congr 1
  funext x
  simp only [Function.comp_apply]
  field_simp
omit [IsProbabilityMeasure μ] in
lemma wci {A : Set ℝ} (hA : A.Countable) (ha : μ Aᶜ = 0) (a : ℝ) :
    ∃ B : Set ℝ, B.Countable ∧ vy μ a Bᶜ = 0 := by
  let f := fun x : ℝ => a*x
  refine ⟨f '' A,hA.image f,?_⟩
  rw [vy,Measure.map_apply (by fun_prop) (hA.image f).measurableSet.compl]
  exact measure_mono_null (fun x h hx => h (mem_image_of_mem f hx)) ha
end Inverse
end MMSE
end
end
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
namespace Inverse
theorem zea :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,he,hn,A,B,hA,hB,ha,hb⟩ := wdm
  let a := ∫ x, x ∂μ
  let b := ∫ x, x ∂ν
  obtain ⟨A',hA',ha'⟩ := zbs hA ha a
  obtain ⟨B',hB',hb'⟩ := zbs hB hb b
  refine ⟨wm μ a,wm ν b,inferInstance,inferInstance,zbe hi a,
    zbe hj b,vcu hi,vcu hj,?_,mt zfn hn,
    A',B',hA',hB',ha',hb'⟩
  intro s hs
  rw [zcs hi,zcs hj,wio hi hj he s hs]
theorem xda :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ s ≥ 0, mmse μ s = mmse ν s) ∧ ¬ vw μ ν ∧
      ∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',he,hn,A,B,hA,hB,ha,hb⟩ := zea
  have h0 := he 0 le_rfl
  rw [xau μ hm,xau ν hm'] at h0
  have hp : 0 < ∫ x, x^2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg (fun x => sq_nonneg x)) fun h => hn ?_
    refine ⟨0,1,Or.inl rfl,?_⟩
    simp only [zero_add,one_mul,Measure.map_id',zero_mass hi h.symm,zero_mass hj (h.trans h0).symm]
  let a := (√(∫ x, x^2 ∂μ))⁻¹
  have hpa : 0 < a := by unfold a; positivity
  have hu : a^2 * (∫ x, x^2 ∂μ) = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  obtain ⟨A',hA',ha'⟩ := wci hA ha a
  obtain ⟨B',hB',hb'⟩ := wci hB hb a
  refine ⟨vy μ a,vy ν a,inferInstance,inferInstance,xbp hi a,
    xbp hj a,vbk hm a,vbk hm' a,?_,?_,?_,mt (zgy hpa) hn,
    A',B',hA',hB',ha',hb'⟩
  · rw [←xau _ (vbk hm a),vbj hi hpa,mul_zero,xau μ hm,hu]
  · rw [←xau _ (vbk hm' a),vbj hj hpa,mul_zero,xau ν hm',←h0,hu]
  intro s hs
  rw [vbj hi hpa,vbj hj hpa,he _ (mul_nonneg (sq_nonneg a) hs)]
end Inverse
end MMSE
end
end


noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE
open Inverse

theorem xbt :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ => x^2) μ ∧ Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x, x ∂μ) = 0 ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x^2 ∂μ) = 1 ∧ (∫ x, x^2 ∂ν) = 1 ∧
      (∀ b η : ℝ, η = 1 ∨ η = -1 → ν ≠ μ.map (fun x => b+η*x)) ∧
      (∃ A B : Set ℝ, A.Countable ∧ B.Countable ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0) ∧
      let P := μ.prod (gaussianReal 0 1)
      let Q := ν.prod (gaussianReal 0 1)
      let X := fun w : ℝ × ℝ => w.1
      let Z := fun w : ℝ × ℝ => w.2
      HasLaw X μ P ∧ HasLaw X ν Q ∧
      HasLaw Z (gaussianReal 0 1) P ∧ HasLaw Z (gaussianReal 0 1) Q ∧
      IndepFun X Z P ∧ IndepFun X Z Q ∧
      ∀ s : ℝ, 0 ≤ s →
        let Y := fun w : ℝ × ℝ => √s * X w + Z w
        let f := fun w => (X w - P[X | MeasurableSpace.comap Y inferInstance] w)^2
        let g := fun w => (X w - Q[X | MeasurableSpace.comap Y inferInstance] w)^2
        Integrable f P ∧ Integrable g Q ∧ (∫ w, f w ∂P) = (∫ w, g w ∂Q) := by
  obtain ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',he,hn,hc⟩ := xda
  have C := canonical hi
  have D := canonical hj
  refine ⟨μ,ν,hμ,hν,hi,hj,hm,hm',hv,hv',fun b r hr h => hn ⟨b,r,hr,h⟩,
    hc,
    C.input,D.input,C.gaussian,D.gaussian,C.indep,D.indep,?_⟩
  intro s hs
  exact ⟨C.vdx s,D.vdx s,
    (C.formula s).2.trans ((he s hs).trans (D.formula s).2.symm)⟩

end MMSE

namespace MMSEBridge

theorem zes {Ω : Type*} (f : Ω → ℝ) {a : ℝ} (ha : a ≠ 0) :
    MeasurableSpace.comap (fun w => a * f w) (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.comap f (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · have e : (fun w => a * f w) = (fun r : ℝ => a * r) ∘ f := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_mul a).comap_le
  · have e : f = (fun r : ℝ => a⁻¹ * r) ∘ (fun w => a * f w) := by
      funext w; simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ ha]
    conv_lhs => rw [e]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_mul a⁻¹).comap_le

theorem vfe {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hi : Integrable X P) :
    OMA.S_mo_406489.mmse P X Y 0 = 0 := by
  unfold OMA.S_mo_406489.mmse
  have e : (fun ω => X ω + Real.sqrt 0 * Y ω) = X := by funext ω; simp
  rw [e]
  have hle : MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ) ≤ ‹MeasurableSpace Ω› :=
    hX.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)] X :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable hle hsm hi]
  simp

theorem vfz {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) {t : ℝ}
    (ht : 0 < t) :
    OMA.S_mo_406489.mmse P X Y t =
      ∫ w, (X w - P[X | MeasurableSpace.comap (fun w => √(1/t) * X w + Y w)
        (inferInstance : MeasurableSpace ℝ)] w)^2 ∂P := by
  unfold OMA.S_mo_406489.mmse
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have e : (fun ω => X ω + Real.sqrt t * Y ω) =
      (fun ω => Real.sqrt t * (√(1/t) * X ω + Y ω)) := by
    funext ω
    have h1 : Real.sqrt t * √(1/t) = 1 := by
      rw [← Real.sqrt_mul ht.le, mul_one_div_cancel ht.ne', Real.sqrt_one]
    rw [mul_add, ← mul_assoc, h1, one_mul]
  rw [e, zes _ hs]

end MMSEBridge

open MMSEBridge in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406489.main) := by
  intro claim
  obtain ⟨μ,ν,hμ,hν,hi,hj,hx,hy,_,_,hn,_,lX,lY,lN,lW,ix,iy,all⟩ :=
    MMSE.xbt
  let γ := gaussianReal 0 1
  have mx : MemLp (fun w : ℝ × ℝ => w.1) 2 (μ.prod γ) :=
    (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr (hi.comp_fst γ)
  have my : MemLp (fun w : ℝ × ℝ => w.1) 2 (ν.prod γ) :=
    (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr (hj.comp_fst γ)
  have eq : ∀ t : ℝ, 0 ≤ t →
      OMA.S_mo_406489.mmse (μ.prod γ) (fun w => w.1) (fun w => w.2) t =
        OMA.S_mo_406489.mmse (ν.prod γ) (fun w => w.1) (fun w => w.2) t := by
    intro t ht
    rcases ht.eq_or_lt with h0 | hp
    · subst h0
      rw [vfe _ _ _ measurable_fst (mx.integrable (by norm_num)),
        vfe _ _ _ measurable_fst (my.integrable (by norm_num))]
    · rw [vfz _ _ _ hp, vfz _ _ _ hp]
      exact (all (1/t) (by positivity)).2.2
  obtain ⟨c, h | h⟩ := claim (ℝ × ℝ) (μ.prod γ) (fun w => w.1) (fun w => w.2)
    (ℝ × ℝ) (ν.prod γ) (fun w => w.1) (fun w => w.2)
    measurable_fst measurable_snd ix lN.map_eq mx
    measurable_fst measurable_snd iy lW.map_eq my eq
  · apply hn c 1 (Or.inl rfl)
    rw [lY.map_eq] at h
    rw [h]
    have e : (fun ω : ℝ × ℝ => ω.1 + c) = (fun x : ℝ => c + 1 * x) ∘ (fun w : ℝ × ℝ => w.1) := by
      funext w; simp only [Function.comp]; ring
    rw [e, ← Measure.map_map (by fun_prop) measurable_fst, lX.map_eq]
  · apply hn c (-1) (Or.inr rfl)
    rw [lY.map_eq] at h
    rw [h]
    have e : (fun ω : ℝ × ℝ => -ω.1 + c) = (fun x : ℝ => c + -1 * x) ∘ (fun w : ℝ × ℝ => w.1) := by
      funext w; simp only [Function.comp]; ring
    rw [e, ← Measure.map_map (by fun_prop) measurable_fst, lX.map_eq]

