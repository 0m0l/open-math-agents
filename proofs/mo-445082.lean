import OMAStatements.S_mo_445082
namespace OMA.S_mo_445082
open Set MeasureTheory Matrix Filter
open scoped ENNReal
private lemma ncI : ¬Countable I := by
  change ¬ (Icc (0:ℝ) 1).Countable
  norm_num
private noncomputable def enc : (Bool × ℝ) ≃ᵐ I :=
  PolishSpace.measurableEquivOfNotCountable not_countable ncI
private noncomputable def code : Plane ≃ᵐ I :=
  MeasurableEquiv.finTwoArrow.trans (PolishSpace.measurableEquivOfNotCountable (α:=ℝ × ℝ) not_countable ncI)
private def slope (b : Bool) : ℝ := if b then 2 else 1
private lemma spos (b : Bool) : 0 < slope b := by cases b <;> norm_num [slope]
private lemma sle (b : Bool) : slope b ≤ 2 := by cases b <;> norm_num [slope]
private noncomputable def crossM (a b : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1/(slope a+slope b), 1/(slope a+slope b);
     slope b/(slope a+slope b), slope a/(slope a+slope b)]
private noncomputable def cross (a b : Bool) (v : Plane) : Plane := (crossM a b) *ᵥ v
private lemma cross_meas (a b : Bool) : Measurable (cross a b) := (crossM a b).mulVecLin.continuous_of_finiteDimensional.measurable
private lemma cross_spec (a b : Bool) (v z : Plane) : cross a b v = z ↔
    v 0 = z 1 - slope a * z 0 ∧ v 1 = z 1 + slope b * z 0 := by
  have h := add_pos (spos a) (spos b)
  have h0 : cross a b v 0 = (v 1-v 0)/(slope a+slope b) := by
    simp [cross,crossM,Matrix.mulVec, dotProduct,Fin.sum_univ_two]; ring
  have h1 : cross a b v 1 = (slope b*v 0+slope a*v 1)/(slope a+slope b) := by
    simp [cross,crossM,Matrix.mulVec, dotProduct,Fin.sum_univ_two]; ring
  constructor
  · rintro rfl
    rw [h0,h1]
    constructor <;> field_simp <;> ring
  · rintro ⟨hu,hv⟩
    ext i
    fin_cases i
    · change cross a b v 0 = z 0
      rw [h0,hu,hv]; field_simp; ring
    · change cross a b v 1 = z 1
      rw [h1,hu,hv]; field_simp; ring
private lemma det_cross (a b : Bool) : (crossM a b).det = -1/(slope a+slope b) := by
  have h := add_pos (spos a) (spos b)
  simp [crossM,Matrix.det_fin_two]
  field_simp
  ring
private def window : Set Plane := Metric.ball 0 (1/16)
private def segment : Set ℝ := Ioc (-1/4) (1/4)
private def square : Set Plane := {v | v 0 ∈ segment ∧ v 1 ∈ segment}
private lemma cross_in (a b : Bool) {v : Plane} (hv : cross a b v ∈ window) : v ∈ square := by
  let z := cross a b v
  have hz : ‖z‖ < 1/16 := by simpa [window,Metric.mem_ball,dist_zero_right] using hv
  have hzi (i : Fin 2) : |z i| < 1/16 := (norm_le_pi_norm z i).trans_lt hz
  have hua := (cross_spec a b v z).mp rfl
  have small (c : Bool) : |slope c * z 0| < 2*(1/16) := by
    rw [abs_mul,abs_of_pos (spos c)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (sle c) (hzi 0) (abs_nonneg _) (by norm_num)
  have h1 := abs_lt.mp (hzi 1)
  have ha := abs_lt.mp (small a)
  have hb := abs_lt.mp (small b)
  change v 0 ∈ Ioc _ _ ∧ v 1 ∈ Ioc _ _
  rw [hua.1,hua.2]
  constructor <;> constructor <;> linarith
private noncomputable def raw (xy : I × I) : Plane :=
  cross (enc.symm xy.1).1 (enc.symm xy.2).1 ![(enc.symm xy.1).2,(enc.symm xy.2).2]
private noncomputable def Z (xy : I × I) : I := code (raw xy)
private lemma raw_meas : Measurable raw := by
  let a (x : I × I) := (enc.symm x.1).1
  let b (x : I × I) := (enc.symm x.2).1
  let v (x : I × I) : Plane := ![(enc.symm x.1).2,(enc.symm x.2).2]
  have ha : Measurable a := measurable_fst.comp (enc.symm.measurable.comp measurable_fst)
  have hb : Measurable b := measurable_fst.comp (enc.symm.measurable.comp measurable_snd)
  have hv : Measurable v := measurable_pi_lambda _ (fun i => by fin_cases i <;>
    first | exact measurable_snd.comp (enc.symm.measurable.comp measurable_fst) | exact measurable_snd.comp (enc.symm.measurable.comp measurable_snd))
  have ht (u w : Bool) : Measurable (fun x : I × I => cross u w (v x)) := (cross_meas u w).comp hv
  have he : raw = fun x => if a x then (if b x then cross true true (v x) else cross true false (v x)) else
      if b x then cross false true (v x) else cross false false (v x) := by
    funext x
    change cross (a x) (b x) (v x) = _
    cases a x <;> cases b x <;> rfl
  rw [he]
  exact Measurable.ite (ha (measurableSet_singleton true)) (Measurable.ite (hb (measurableSet_singleton true)) (ht _ _) (ht _ _))
    (Measurable.ite (hb (measurableSet_singleton true)) (ht _ _) (ht _ _))
private lemma zrect : rectangular Z := by
  intro w
  let z := code.symm w
  let A : Set I := {x | (enc.symm x).2 = z 1-slope (enc.symm x).1 * z 0}
  let B : Set I := {x | (enc.symm x).2 = z 1+slope (enc.symm x).1 * z 0}
  have hsl : Measurable fun x : I => slope (enc.symm x).1 :=
    (Measurable.of_discrete (f:=slope)).comp (measurable_fst.comp enc.symm.measurable)
  refine ⟨A,B,measurableSet_eq_fun (measurable_snd.comp enc.symm.measurable) (measurable_const.sub (hsl.mul_const _)),
    measurableSet_eq_fun (measurable_snd.comp enc.symm.measurable) (measurable_const.add (hsl.mul_const _)),?_⟩
  ext xy
  change code (raw xy) = w ↔ _
  rw [show code (raw xy) = w ↔ raw xy = z from code.toEquiv.eq_symm_apply.symm]
  exact cross_spec _ _ _ _
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open Set MeasureTheory Matrix
open scoped ENNReal
private noncomputable def ν : Measure ℝ := volume.restrict segment
private instance : IsFiniteMeasure ν := by
  refine ⟨?_⟩
  simp [ν,segment,Real.volume_Ioc]
private noncomputable def piece (a : Bool) (u : ℝ) : I := enc (a,u)
private lemma piece_meas (a : Bool) : Measurable (piece a) :=
  enc.measurable.comp (measurable_const.prodMk measurable_id)
private noncomputable def onLines (a : Bool) : Measure I := ν.map (piece a)
private noncomputable def M : Measure I := onLines false + onLines true
private instance (a : Bool) : IsFiniteMeasure (onLines a) := by unfold onLines; infer_instance
private instance : IsProbabilityMeasure M := by
  refine ⟨?_⟩
  simp only [M,Measure.add_apply,onLines,Measure.map_apply (piece_meas _) MeasurableSet.univ,preimage_univ,
    ν,Measure.restrict_apply_univ,segment,Real.volume_Ioc]
  norm_num [←ENNReal.ofReal_add]
private noncomputable def tag (x : I) : Bool := (enc.symm x).1
private lemma tag_meas : Measurable tag := measurable_fst.comp enc.symm.measurable
private def tests (q : Bool → Bool → Bool) : Set (I × I) := {w | q (tag w.1) (tag w.2)=true}
private lemma tests_meas (q : Bool → Bool → Bool) : MeasurableSet (tests q) := by
  apply (Measurable.of_discrete (f:=fun ab : Bool × Bool => q ab.1 ab.2)).comp
    ((tag_meas.comp measurable_fst).prodMk (tag_meas.comp measurable_snd)) (measurableSet_singleton true)
private lemma branch (a b : Bool) (H : Set Plane) (hH : MeasurableSet H) (hsub : H ⊆ window) :
    (ν.prod ν) ((fun uv : ℝ × ℝ => cross a b ![uv.1,uv.2]) ⁻¹' H) =
      ENNReal.ofReal (slope a+slope b) * volume H := by
  let k : ℝ × ℝ → Plane := fun uv => cross a b ![uv.1,uv.2]
  have hk : Measurable k := (cross_meas _ _).comp MeasurableEquiv.finTwoArrow.symm.measurable
  change ν.prod ν (k ⁻¹' H) = _
  rw [ν,Measure.prod_restrict,Measure.restrict_apply (hk hH)]
  have hsub' : k ⁻¹' H ⊆ segment ×ˢ segment := by
    intro v hv
    exact cross_in a b (v:=![v.1,v.2]) (hsub hv)
  rw [inter_eq_left.mpr hsub']
  change (volume : Measure (ℝ × ℝ)) (k ⁻¹' H) = _
  rw [←(volume_preserving_finTwoArrow ℝ).map_eq, Measure.map_apply MeasurableEquiv.finTwoArrow.measurable (hk hH)]
  have he : (MeasurableEquiv.finTwoArrow ⁻¹' (k ⁻¹' H)) = cross a b ⁻¹' H := by
    ext v
    change cross a b ![v 0,v 1] ∈ H ↔ cross a b v ∈ H
    rw [show ![v 0,v 1] = v from funext (fun i => by fin_cases i <;> rfl)]
  rw [he,←Measure.map_apply (cross_meas _ _) hH]
  have hd := add_pos (spos a) (spos b)
  have dm : (crossM a b).det ≠ 0 := by rw [det_cross]; positivity
  change (volume.map ((crossM a b).toLin')) H = _
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi dm,Measure.smul_apply,smul_eq_mul,det_cross]
  congr 2
  rw [inv_div,div_neg,div_one,abs_neg,abs_of_pos hd]
private lemma cell (a b : Bool) (q : Bool → Bool → Bool) (H : Set Plane) (hH : MeasurableSet H) (hsub : H ⊆ window) :
    ((onLines a).prod (onLines b)).real ((raw ⁻¹' H) ∩ tests q) = (if q a b then slope a+slope b else 0)*volume.real H := by
  classical
  unfold Measure.real onLines
  rw [Measure.map_prod_map _ _ (piece_meas _) (piece_meas _),
    Measure.map_apply ((piece_meas _).prodMap (piece_meas _)) ((raw_meas hH).inter (tests_meas _))]
  have he : Prod.map (piece a) (piece b) ⁻¹' ((raw ⁻¹' H) ∩ tests q) =
      if q a b then (fun uv : ℝ × ℝ => cross a b ![uv.1,uv.2]) ⁻¹' H else ∅ := by
    ext v
    cases hq : q a b <;> simp [tests,raw,tag,piece,hq]
  rw [he]
  cases hq : q a b
  · simp
  · simp only [if_true]
    rw [branch _ _ _ hH hsub, ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_pos (spos _) (spos _)).le]
private lemma total (q : Bool → Bool → Bool) (H : Set Plane) (hH : MeasurableSet H) (hsub : H ⊆ window) :
    (M.prod M).real ((raw ⁻¹' H) ∩ tests q) =
    ((if q false false then 2 else 0)+(if q false true then 3 else 0)+
      (if q true false then 3 else 0)+(if q true true then 4 else 0):ℝ)*volume.real H := by
  simp only [M, Measure.add_prod, Measure.prod_add]
  simp (disch := finiteness) only [measureReal_add_apply]
  rw [cell false false q H hH hsub, cell false true q H hH hsub, cell true false q H hH hsub,cell true true q H hH hsub]
  cases q false false <;> cases q false true <;> cases q true false <;> cases q true true <;> norm_num [slope] <;> ring
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open MeasureTheory Set Filter
open scoped ENNReal
private lemma local_cond {Ω T : Type*} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → T) (hf : Measurable f)
    (W : Set T) (hW : MeasurableSet W) (A : Set Ω) (hA : MeasurableSet A) (c : ℝ)
    (h : ∀ H : Set T, MeasurableSet H → H ⊆ W → μ.real (f ⁻¹' H ∩ A) = c*μ.real (f ⁻¹' H)) :
    ∀ᵐ ω ∂μ, f ω ∈ W → μ[A.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap f mT] ω = c := by
  classical
  let m := MeasurableSpace.comap f mT
  let E := f ⁻¹' W
  have hm : m ≤ mΩ := hf.comap_le
  have he : MeasurableSet[m] E := ⟨W,hW,rfl⟩
  let g := A.indicator (fun _ => (1:ℝ))
  have hint : Integrable g μ := (integrable_const _).indicator hA
  have had : (E.indicator fun _ => c) =ᵐ[μ] μ[E.indicator g | m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (hint.indicator (hm _ he))
    · intro s _ _
      exact ((integrable_const _).indicator (hm _ he)).integrableOn
    · intro s hs _
      obtain ⟨H,hH,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
      rw [setIntegral_indicator (hm _ he),setIntegral_indicator (hm _ he)]
      change (∫ _ in (f ⁻¹' H) ∩ (f ⁻¹' W), c ∂μ) = ∫ x in (f ⁻¹' H) ∩ (f ⁻¹' W), A.indicator (fun _ => (1:ℝ)) x ∂μ
      rw [setIntegral_indicator hA,setIntegral_const,setIntegral_const,← preimage_inter,h (H ∩ W) (hH.inter hW) inter_subset_right]
      simp [mul_comm]
    · exact (measurable_const.indicator he).aestronglyMeasurable
  have heq := had.trans (condExp_indicator hint he)
  filter_upwards [heq] with ω hω
  intro hw
  have hw' : ω ∈ E := hw
  simpa [hw'] using hω.symm
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
private lemma fibre_cond {Ω T : Type*} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
    [MeasurableSingletonClass T] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → T)
    (hf : Measurable f) (z : T) (A : Set Ω) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, f ω = z → μ[A.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap f mT] ω =
      μ.real (f ⁻¹' {z} ∩ A) / μ.real (f ⁻¹' {z}) := by
  apply local_cond μ f hf {z} (measurableSet_singleton _) A hA _
  intro H _ hsub
  rcases subset_singleton_iff_eq.mp hsub with rfl|rfl
  · simp
  · by_cases hz : μ.real (f ⁻¹' {z}) = 0
    · have ha : μ.real (f ⁻¹' {z} ∩ A) ≤ 0 := hz ▸ (measureReal_mono (μ:=μ) (inter_subset_left : f ⁻¹' {z} ∩ A ⊆ f ⁻¹' {z}))
      simp [hz,le_antisymm ha measureReal_nonneg]
    · field_simp
private lemma countable_suffices (f : I × I → I) (hf : Measurable f) (hc : (range f).Countable)
    (hr : rectangular f) (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
      (Prod.fst : I × I → I) Prod.snd (μ.prod ν) := by
  classical
  apply (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd).mpr
  intro A B hA hB
  let X : Set (I × I) := Prod.fst ⁻¹' A
  let Y : Set (I × I) := Prod.snd ⁻¹' B
  have hc' (E : Set (I × I)) (hE : MeasurableSet E) :
      ∀ᵐ ω ∂μ.prod ν, (μ.prod ν)[E.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap f inferInstance] ω =
        (μ.prod ν).real (f ⁻¹' {f ω} ∩ E)/(μ.prod ν).real (f ⁻¹' {f ω}) := by
    have hall := (ae_ball_iff hc).mpr (fun z _ => fibre_cond (μ.prod ν) f hf z E hE)
    filter_upwards [hall] with ω hω
    exact hω (f ω) (mem_range_self _) rfl
  filter_upwards [hc' X (measurable_fst hA),hc' Y (measurable_snd hB),hc' (X ∩ Y) ((measurable_fst hA).inter (measurable_snd hB))] with ω hx hy hxy
  change _ = (μ.prod ν)[X.indicator (fun _ => (1:ℝ)) | _] ω * (μ.prod ν)[Y.indicator (fun _ => (1:ℝ)) | _] ω
  rw [hx,hy]; apply hxy.trans
  obtain ⟨S,T,_,_,he⟩ := hr (f ω)
  rw [he]
  have ha : (S ×ˢ T) ∩ X = (S ∩ A) ×ˢ T := by ext x; simp [X,and_assoc,and_comm]
  have hb : (S ×ˢ T) ∩ Y = S ×ˢ (T ∩ B) := by ext x; simp [Y,and_left_comm,and_comm]
  have hab : (S ×ˢ T) ∩ (X ∩ Y) = (S ∩ A) ×ˢ (T ∩ B) := by ext x; simp [X,Y,and_assoc,and_left_comm,and_comm]
  rw [ha,hb,hab]
  simp only [measureReal_prod_prod]
  by_cases hS : μ.real S = 0 <;> by_cases hT : ν.real T = 0
  all_goals first | simp [hS,hT] | field_simp
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
private noncomputable def coins (a b : I) : Measure I := (1/2:ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)
private instance (a b : I) : IsProbabilityMeasure (coins a b) := by
  refine ⟨?_⟩
  simp [coins,Measure.smul_apply,smul_eq_mul,Measure.add_apply]
  exact ENNReal.inv_two_add_inv_two
private lemma charged (a b : I) (x : I) (hx : x=a ∨ x=b) : 0 < (coins a b) {x} := by
  simp only [coins,Measure.smul_apply,smul_eq_mul,Measure.add_apply]
  apply ENNReal.mul_pos (by norm_num)
  rcases hx with rfl|rfl
  · rw [Measure.dirac_apply_of_mem (mem_singleton x)]
    positivity
  · rw [Measure.dirac_apply_of_mem (mem_singleton x)]
    positivity
private lemma atom_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω} (hx : 0 < μ {x}) (S : Set Ω) (h : x ∈ S) : 0 < μ.real S := by
  apply ENNReal.toReal_pos (hx.trans_le (measure_mono (singleton_subset_iff.mpr h))).ne' (measure_ne_top _ _)
private lemma ae_at_atom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {x : Ω} (hx : 0 < μ {x})
    {P : Ω → Prop} (hp : ∀ᵐ ω ∂μ, P ω) : P x := by
  by_contra hn
  exact hx.ne' (measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hp))
private lemma complete_corner (f : I × I → I) (hf : Measurable f) (hp : preserves f hf)
    (x y u v z : I) (hxy : f (x,y) = z) (huv : f (u,v) = z) : f (x,v)=z := by
  classical
  let μ := coins x u
  let ν := coins y v
  let P := μ.prod ν
  let A : Set (I × I) := Prod.fst ⁻¹' {x}
  let B : Set (I × I) := Prod.snd ⁻¹' {v}
  let E := f ⁻¹' {z}
  have hA : MeasurableSet A := measurable_fst (measurableSet_singleton _)
  have hB : MeasurableSet B := measurable_snd (measurableSet_singleton _)
  have h₁ : 0 < P {(x,y)} := by
    rw [←singleton_prod_singleton,Measure.prod_prod]
    exact ENNReal.mul_pos (charged x u x (Or.inl rfl)).ne' (charged y v y (Or.inl rfl)).ne'
  have h₂ : 0 < P {(u,v)} := by
    rw [←singleton_prod_singleton,Measure.prod_prod]
    exact ENNReal.mul_pos (charged x u u (Or.inr rfl)).ne' (charged y v v (Or.inr rfl)).ne'
  have hz : 0 < P.real E := atom_real P h₁ E hxy
  have ha : 0 < P.real (E ∩ A) := atom_real P h₁ _ ⟨hxy,rfl⟩
  have hb : 0 < P.real (E ∩ B) := atom_real P h₂ _ ⟨huv,rfl⟩
  have hi := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd).mp (hp μ ν)
    {x} {v} (measurableSet_singleton _) (measurableSet_singleton _)
  have h := ae_at_atom P h₁ hi
  have ea := ae_at_atom P h₁ (fibre_cond P f hf z A hA)
  have eb := ae_at_atom P h₁ (fibre_cond P f hf z B hB)
  have ec := ae_at_atom P h₁ (fibre_cond P f hf z (A∩B) (hA.inter hB))
  change P[(A∩B).indicator (fun _ => (1:ℝ)) | _] (x,y) = P[A.indicator (fun _ => (1:ℝ)) | _] (x,y) * P[B.indicator (fun _ => (1:ℝ)) | _] (x,y) at h
  rw [ec hxy,ea hxy,eb hxy] at h
  by_contra hn
  have hnil : E ∩ (A ∩ B) = ∅ := by
    ext w
    rcases w with ⟨u',v'⟩
    simp only [mem_inter_iff,mem_empty_iff_false,iff_false]
    rintro ⟨hf',heu,hev⟩
    change u'=x at heu
    change v'=v at hev
    subst u'; subst v'; exact hn hf'
  change P.real (E ∩ (A ∩ B))/P.real E = _ at h
  rw [hnil,measureReal_empty,zero_div] at h
  exact (mul_pos (div_pos ha hz) (div_pos hb hz)).ne' h.symm
private lemma required (f : I × I → I) (hf : Measurable f) (hp : preserves f hf) : rectangular f := by
  intro z
  by_cases hz : (f ⁻¹' {z}).Nonempty
  · obtain ⟨⟨u,v⟩,huv⟩ := hz
    let A := (fun x : I => f (x,v)) ⁻¹' {z}
    let B := (fun y : I => f (u,y)) ⁻¹' {z}
    refine ⟨A,B,(hf.comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton _),
      (hf.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton _),?_⟩
    ext ⟨x,y⟩
    change f (x,y)=z ↔ f (x,v)=z ∧ f (u,y)=z
    exact ⟨fun h => ⟨complete_corner f hf hp x y u v z h huv, complete_corner f hf hp u v x y z huv h⟩,
      fun h => complete_corner f hf hp x v u y z h.1 h.2⟩
  · exact ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,by simpa using not_nonempty_iff_eq_empty.mp hz⟩
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped Topology
private noncomputable def observed (f : I × I → I) (hf : Measurable f) :
    Filtration ℕ (inferInstance : MeasurableSpace (I × I)) where
  seq n := MeasurableSpace.comap f (countableFiltration I n)
  mono' _ _ h := MeasurableSpace.comap_mono ((countableFiltration I).mono h)
  le' n := (MeasurableSpace.comap_mono ((countableFiltration I).le n)).trans hf.comap_le
private lemma observed_sup (f : I × I → I) (hf : Measurable f) :
    (⨆ n, observed f hf n) = MeasurableSpace.comap f inferInstance := by
  change (⨆ n, MeasurableSpace.comap f (countableFiltration I n)) = _
  rw [←MeasurableSpace.comap_iSup,iSup_countableFiltration]
private lemma finite_observation (P : Measure (I × I)) [IsProbabilityMeasure P] (f : I × I → I)
    (hf : Measurable f) (A : Set (I × I)) (hA : MeasurableSet A) (n : ℕ) :
    ∀ᵐ ω ∂P, cellMass P f A n ω = P[A.indicator (fun _ => (1:ℝ)) | observed f hf n] ω := by
  classical
  let K := countablePartition I n
  let mK : MeasurableSpace K := ⊤
  let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  let label (v : I) : K := ⟨countablePartitionSet n v,countablePartitionSet_mem _ _⟩
  have hm : @Measurable I K (countableFiltration I n) mK label := measurable_countablePartitionSet_subtype n mK
  have hs : MeasurableSpace.comap label mK = countableFiltration I n := by
    apply le_antisymm hm.comap_le
    apply generateFrom_le
    intro s h
    refine ⟨{⟨s,h⟩},trivial,?_⟩
    ext v
    change label v = ⟨s,h⟩ ↔ v ∈ s
    exact (Subtype.ext_iff).trans (countablePartitionSet_eq_iff v h)
  let g := label ∘ f
  have hg : Measurable g := (hm.mono ((countableFiltration I).le n) le_rfl).comp hf
  have hσ : MeasurableSpace.comap g mK = observed f hf n := by
    rw [show g=label ∘ f from rfl,←MeasurableSpace.comap_comp,hs]
    rfl
  let : Countable K := (finite_countablePartition I n).countable
  have hall := ae_all_iff.mpr (fun k : K => fibre_cond P g hg k A hA)
  filter_upwards [hall] with ω hw
  have he := hw (g ω) rfl
  rw [hσ] at he
  have hcell : g ⁻¹' {g ω} = f ⁻¹' countablePartitionSet n (f ω) := by
    ext v
    change label (f v) = label (f ω) ↔ f v ∈ countablePartitionSet n (f ω)
    exact Subtype.ext_iff.trans (countablePartitionSet_eq_iff (f v) (countablePartitionSet_mem _ _))
  rw [hcell] at he
  exact he.symm
private lemma cell_limit (P : Measure (I × I)) [IsProbabilityMeasure P] (f : I × I → I) (hf : Measurable f)
    (A : Set (I × I)) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cellMass P f A n ω) atTop (𝓝 (P[A.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap f inferInstance] ω)) := by
  have he := tendsto_ae_condExp (μ:=P) (ℱ:=observed f hf) (A.indicator (fun _ => (1:ℝ)))
  rw [observed_sup] at he
  filter_upwards [he, ae_all_iff.mpr (finite_observation P f hf A hA)] with ω hω hcell
  exact hω.congr (fun n => (hcell n).symm)
private lemma exact_test (f : I × I → I) (hf : Measurable f) (μ ν : Measure I)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le (Prod.fst : I × I → I) Prod.snd (μ.prod ν) ↔ cellTest μ ν f := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd]
  unfold cellTest
  apply forall_congr' (fun A => forall_congr' (fun B => forall_congr' (fun hA => forall_congr' (fun hB => ?_))))
  let X : Set (I × I) := Prod.fst ⁻¹' A
  let Y : Set (I × I) := Prod.snd ⁻¹' B
  have he : A ×ˢ B = X ∩ Y := rfl
  rw [he]
  have lh := cell_limit (μ.prod ν) f hf (X ∩ Y) ((measurable_fst hA).inter (measurable_snd hB))
  have la := cell_limit (μ.prod ν) f hf X (measurable_fst hA)
  have lb := cell_limit (μ.prod ν) f hf Y (measurable_snd hB)
  constructor
  · intro h
    filter_upwards [h,lh,la,lb] with ω hw hl ha hb
    have ht := hl.sub (ha.mul hb)
    change (μ.prod ν)[(X ∩ Y).indicator (fun _ => (1:ℝ)) | _] ω =
        (μ.prod ν)[X.indicator (fun _ => (1:ℝ)) | _] ω * (μ.prod ν)[Y.indicator (fun _ => (1:ℝ)) | _] ω at hw
    rw [sub_eq_zero.mpr hw] at ht
    exact ht
  · intro h
    filter_upwards [h,lh,la,lb] with ω hw hl ha hb
    exact sub_eq_zero.mp (tendsto_nhds_unique (hl.sub (ha.mul hb)) hw)
end OMA.S_mo_445082
namespace OMA.S_mo_445082
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
private lemma counter :
    ∃ (f : I × I → I) (hf : Measurable f), rectangular f ∧
      ¬CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
        (Prod.fst : I × I → I) Prod.snd ((volume : Measure I).prod volume) := by
  classical
  obtain ⟨d,hd,hdM⟩ := M.exists_measurable_map_eq
  let g : I × I → I × I := Prod.map d d
  have hg : Measurable g := hd.prodMap hd
  let μ : Measure (I × I) := (volume : Measure I).prod volume
  have hm : μ.map g = M.prod M := by rw [←hdM, Measure.map_prod_map _ _ hd hd]
  let R : I × I → Plane := raw ∘ g
  have hR : Measurable R := raw_meas.comp hg
  let L : Set I := {x | tag (d x) = false}
  have hL : MeasurableSet L := (tag_meas.comp hd) (measurableSet_singleton false)
  let A : Set (I × I) := Prod.fst ⁻¹' L
  let B : Set (I × I) := Prod.snd ⁻¹' L
  have hA : MeasurableSet A := measurable_fst hL
  have hB : MeasurableSet B := measurable_snd hL
  have formula (q : Bool → Bool → Bool) (H : Set Plane) (hH : MeasurableSet H) (hs : H ⊆ window) :
      μ.real ((R ⁻¹' H) ∩ (g ⁻¹' tests q)) =
      ((if q false false then 2 else 0)+(if q false true then 3 else 0)+
        (if q true false then 3 else 0)+(if q true true then 4 else 0):ℝ)*volume.real H := by
    have h := total q H hH hs
    rw [←hm,Measure.real,Measure.map_apply hg ((raw_meas hH).inter (tests_meas _))] at h
    exact h
  have dataP (H : Set Plane) (hH : MeasurableSet H) (hs : H ⊆ window) :
      μ.real (R ⁻¹' H) = 12*volume.real H ∧
      μ.real ((R ⁻¹' H) ∩ A) = 5*volume.real H ∧
      μ.real ((R ⁻¹' H) ∩ B) = 5*volume.real H ∧
      μ.real ((R ⁻¹' H) ∩ (A ∩ B)) = 2*volume.real H := by
    have ht : g ⁻¹' tests (fun _ _ => true) = univ := by ext x; simp [tests]
    have hta : g ⁻¹' tests (fun a _ => !a) = A := by ext x; simp [g,tests,A,L]
    have htb : g ⁻¹' tests (fun _ b => !b) = B := by ext x; simp [g,tests,B,L]
    have htab : g ⁻¹' tests (fun a b => !a && !b) = A ∩ B := by ext x; simp [g,tests,A,B,L]
    refine ⟨?_,?_,?_,?_⟩
    · have h := formula (fun _ _ => true) H hH hs
      norm_num [ht] at h
      exact h
    · have h := formula (fun a _ => !a) H hH hs
      norm_num [hta] at h
      exact h
    · have h := formula (fun _ b => !b) H hH hs
      norm_num [htb] at h
      exact h
    · simpa [htab] using formula (fun a b => !a && !b) H hH hs
  have hW : MeasurableSet window := Metric.isOpen_ball.measurableSet
  have hpos : 0 < (volume : Measure Plane).real window := by
    have hne : (volume : Measure Plane) window ≠ 0 := Metric.isOpen_ball.measure_ne_zero _ ⟨0,Metric.mem_ball_self (by norm_num)⟩
    exact lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ball_lt_top.ne)).mpr hne).symm
  have hmass := (dataP window hW Subset.rfl).1
  have hnot : ¬CondIndepFun (MeasurableSpace.comap R inferInstance) hR.comap_le (Prod.fst : I × I → I) Prod.snd μ := by
    intro hci
    have hf := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd).mp hci L L hL hL
    have hca := local_cond μ R hR window hW A hA (5/12) (by
      intro H hH hs; obtain ⟨hu,ha,_,_⟩ := dataP H hH hs; rw [hu,ha]; ring)
    have hcb := local_cond μ R hR window hW B hB (5/12) (by
      intro H hH hs; obtain ⟨hu,_,hb,_⟩ := dataP H hH hs; rw [hu,hb]; ring)
    have hcc := local_cond μ R hR window hW (A ∩ B) (hA.inter hB) (1/6) (by
      intro H hH hs; obtain ⟨hu,_,_,hc⟩ := dataP H hH hs; rw [hu,hc]; ring)
    have hz : ∀ᵐ x ∂μ, x ∉ R ⁻¹' window := by
      filter_upwards [hf,hca,hcb,hcc] with x he ha hb hc
      intro hx
      change μ[(A ∩ B).indicator (fun _ => (1:ℝ)) | _] x = μ[A.indicator (fun _ => (1:ℝ)) | _] x * μ[B.indicator (fun _ => (1:ℝ)) | _] x at he
      rw [hc hx,ha hx,hb hx] at he
      norm_num at he
    have hzero : μ.real (R ⁻¹' window) = 0 := by simp [Measure.real,measure_eq_zero_iff_ae_notMem.mpr hz]
    linarith
  let f : I × I → I := code ∘ R
  have hf : Measurable f := code.measurable.comp hR
  refine ⟨f,hf,?_,?_⟩
  · intro z
    obtain ⟨s,t,hs,ht,he⟩ := zrect z
    exact ⟨d ⁻¹' s,d ⁻¹' t,hd hs,hd ht,show g ⁻¹' (Z ⁻¹' {z}) = _ by rw [he]; rfl⟩
  · have hσ : MeasurableSpace.comap f inferInstance = MeasurableSpace.comap R inferInstance := by
      dsimp only [f]
      rw [←MeasurableSpace.comap_comp,code.measurableEmbedding.comap_eq]
    simpa only [hσ] using hnot
end OMA.S_mo_445082
open OMA.S_mo_445082
theorem OMA.solution : type_of% @OMA.S_mo_445082.main := by
  exact ⟨exact_test,required,fun f hf hc => ⟨fun hr μ ν _ _ => countable_suffices f hf hc hr μ ν,required f hf⟩,counter⟩
