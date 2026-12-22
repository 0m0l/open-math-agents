import OMAStatements.S_mo_87864
import Mathlib

-- Problem: mo-87864
-- Upstream: https://mathoverflow.net/questions/87864
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open MeasureTheory ProbabilityTheory Set OMA.S_mo_87864
open scoped NNReal ENNReal

namespace OMA.Aux_mo_87864

lemma weights (t : ℝ≥0) : survive t + jump t = 1 := by
  have h : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  unfold survive jump
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr h)]
  simp

lemma surv (s t : ℝ≥0) : survive (s+t) = survive s * survive t := by
  simp [survive, mul_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma jumps (s t : ℝ≥0) : jump (s+t) = survive s * jump t + jump s := by
  have h (u : ℝ≥0) : 0 ≤ 1 - Real.exp (-(u : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp))
  unfold survive jump
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (h t)) (h s),
    NNReal.coe_add, neg_add, Real.exp_add]
  congr 1
  ring

variable {X : Type} [MeasurableSpace X] {A : X → ℝ → X} {p : X}

lemma orbit (ha : action A p) (x : X) : Measurable (A x) :=
  ha.1.comp measurable_prodMk_left

lemma trans (ha : action A p) : transitions (law A p) := by
  have hm (t : ℝ≥0) (E : Set X) (hE : MeasurableSet E) :
      Measurable fun x => (gaussianReal 0 t).map (A x) E := by
    simp_rw [Measure.map_apply (orbit ha _) hE]
    exact measurable_measure_prodMk_left (ha.1 hE)
  have hl (t : ℝ≥0) : Measurable (law A p t) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.mul (hm t E hE)).add measurable_const
  refine ⟨hl, ?_, ?_, ?_⟩
  · intro t x
    constructor
    simp [law, Measure.map_apply (orbit ha x), weights]
  · intro x
    simp [law, jump, survive, gaussianReal_zero_var, Measure.map_dirac' (orbit ha x), ha.2.1]
  intro s t x
  have hp : law A p t p = Measure.dirac p := by
    have e : A p = fun _ => p := funext ha.2.2.2
    simp [law, e, Measure.map_const, ← add_smul, weights]
  ext E hE
  have hc : (∫⁻ y, (gaussianReal 0 t).map (A y) E ∂((gaussianReal 0 s).map (A x))) =
      (gaussianReal 0 (s+t)).map (A x) E := by
    have eq : (gaussianReal 0 s).conv (gaussianReal 0 t) = gaussianReal 0 (s+t) := by
      rw [gaussianReal_conv_gaussianReal, zero_add]
    rw [lintegral_map (hm t E hE) (orbit ha x), ← eq, Measure.conv,
      Measure.map_apply (orbit ha x) hE, Measure.map_apply (show Measurable (fun z : ℝ × ℝ => z.1 + z.2) by fun_prop)
        (orbit ha x hE), Measure.prod_apply ((show Measurable (fun z : ℝ × ℝ => z.1 + z.2) by fun_prop) (orbit ha x hE))]
    apply lintegral_congr
    intro u
    rw [Measure.map_apply (orbit ha _) hE]
    congr 1
    ext v
    simp [ha.2.2.1]
  rw [Measure.bind_apply hE (hl t).aemeasurable]
  have he : Measurable (fun a => law A p t a E) := (Measure.measurable_coe hE).comp (hl t)
  unfold law at hp he ⊢
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ he, hp]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hw : Measurable (fun y => survive t * (gaussianReal 0 t).map (A y) E) :=
    measurable_const.mul (hm t E hE)
  rw [lintegral_add_left hw,
    lintegral_const_mul _ (hm t E hE), hc, lintegral_const,
    Measure.map_apply (orbit ha x) MeasurableSet.univ, preimage_univ, measure_univ,
    surv, jumps]
  ring

end OMA.Aux_mo_87864

open OMA.Aux_mo_87864

theorem OMA.solution : type_of% @OMA.S_mo_87864.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ p
    exact ⟨⟨measurable_fst, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
      fun _ ha => trans ha⟩
  · intro X _ _ p A ha hcont Ω _ P _ B hb hm ν _ hν x
    constructor
    · intro t
      have hf := (orbit ha x).comp (hm t)
      have hg : Measurable (path A p x B t) :=
        Measurable.ite (measurable_snd measurableSet_Ioi) (hf.comp measurable_fst) measurable_const
      refine ⟨hg.aemeasurable, ?_⟩
      ext E hE
      let S := (A x ∘ B t) ⁻¹' E
      let T := (fun _ : Ω => p) ⁻¹' E
      have de : path A p x B t ⁻¹' E = (S ×ˢ Ioi t) ∪ (T ×ˢ Iic t) := by
        ext w
        by_cases h : t < w.2
        · simp [path, S, h, h.not_ge]
        · simp [path, T, h, le_of_not_gt h]
      have hd : Disjoint (S ×ˢ Ioi t) (T ×ˢ Iic t) :=
        disjoint_left.mpr fun w h k => (not_lt_of_ge (show w.2 ≤ t from k.2)) (show t < w.2 from h.2)
      have e : P T = Measure.dirac p E := by
        change P ((fun _ : Ω => p) ⁻¹' E) = _
        rw [← Measure.map_apply measurable_const hE, Measure.map_const, measure_univ, one_smul]
      rw [Measure.map_apply hg hE, de, measure_union hd
        ((measurable_const hE).prod measurableSet_Iic), Measure.prod_prod, Measure.prod_prod,
        (hν t).1, (hν t).2, e]
      simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [← (hb.toIsPreBrownianReal.hasLaw_eval t).map_eq, Measure.map_map (orbit ha x) (hm t),
        Measure.map_apply hf hE, mul_comm (P S), mul_comm (Measure.dirac p E)]
    · filter_upwards [hb.cont] with w hw
      intro τ
      have ec : EqOn (fun t => path A p x B t (w, τ)) (fun t => A x (B t w)) (Iio τ) :=
        fun t ht => if_pos ht
      have c := (hcont x).comp hw
      exact ⟨c.continuousOn.congr ec,
        (c.continuousWithinAt (x := τ) (s := Iio τ)).tendsto.congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin ec.symm),
        fun _ h => if_neg (not_lt_of_ge h)⟩
  · intro X _ _ _ _ p f hf hi hp
    have emb := hf.measurableEmbedding hi
    obtain ⟨g, hg, eg⟩ := emb.exists_measurable_extend (measurable_id (α := ℝ)) (fun _ => inferInstance)
    let A : X → ℝ → X := fun x v => if x ∈ range f then f (g x + v) else x
    have onf (u v : ℝ) : A (f u) v = f (u+v) := by
      have e : g (f u) = u := congrFun eg u
      simp [A, e]
    have off (x : X) (h : x ∉ range f) (v : ℝ) : A x v = x := if_neg h
    refine ⟨A, ⟨?_, ?_, ?_, off p hp⟩, ?_, onf⟩
    · exact Measurable.ite (measurable_fst emb.measurableSet_range)
        (hf.measurable.comp ((hg.comp measurable_fst).add measurable_snd)) measurable_fst
    · intro x
      by_cases h : x ∈ range f
      · obtain ⟨u, rfl⟩ := h
        rw [onf, add_zero]
      exact off x h _
    · intro x u v
      by_cases h : x ∈ range f
      · obtain ⟨a, rfl⟩ := h
        simp only [onf, add_assoc]
      rw [off x h, off x h, off x h]
    · intro x
      by_cases h : x ∈ range f
      · obtain ⟨a, rfl⟩ := h
        rw [show A (f a) = fun v => f (a+v) from funext (onf a)]
        exact hf.comp (continuous_const.add continuous_id)
      rw [show A x = fun _ => x from funext (off x h)]
      exact continuous_const
  · intro X _ _ f hf u v
    exact (isPreconnected_range hf).subsingleton (mem_range_self u) (mem_range_self v)
