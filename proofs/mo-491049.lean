import OMAStatements.S_mo_491049
import Mathlib

open OMA.S_mo_491049 MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace OMA.P_mo_491049

lemma interval_lt (v : ℝ≥0) (hv : v ≠ 0) (d r : ℝ) (hd : d ≠ 0) (hr : 0 < r) :
    gaussianReal 0 v (Icc (d-r) (d+r)) < gaussianReal 0 v (Icc (-r) r) := by
  let E := Icc (d-r) (d+r)
  let C := Icc (-r) r
  let μ := gaussianReal 0 v
  have he : MeasurableSet E := measurableSet_Icc
  have hc : MeasurableSet C := measurableSet_Icc
  have hp : MeasurePreserving (fun x : ℝ => d-x) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) d).comp (Measure.measurePreserving_neg volume)
  have hpre : (fun x : ℝ => d-x) ⁻¹' (C \ E) = E \ C := by
    ext x
    simp [E, C]
  have hvol : volume (E \ C) ≠ 0 := by
    intro hz
    rcases lt_or_gt_of_ne hd with h | h
    · have hs : Ioo (d-r) (min (-r) (d+r)) ⊆ E \ C := by
        intro x hx
        simp only [mem_sdiff, E, C, mem_Icc] 
        have h₁ := hx.1
        have h₂ := lt_min_iff.mp hx.2
        exact ⟨⟨h₁.le,h₂.2.le⟩,fun hh => (not_lt_of_ge hh.1) h₂.1⟩
      have hz' := measure_mono_null hs hz
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
      have : d-r < min (-r) (d+r) := lt_min (by linarith) (by linarith)
      linarith
    · have hs : Ioo (max r (d-r)) (d+r) ⊆ E \ C := by
        intro x hx
        simp only [mem_sdiff, E, C, mem_Icc]
        have h₁ := max_lt_iff.mp hx.1
        exact ⟨⟨h₁.2.le,hx.2.le⟩,fun hh => (not_lt_of_ge hh.2) h₁.1⟩
      have hz' := measure_mono_null hs hz
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
      have : max r (d-r) < d+r := max_lt (by linarith) (by linarith)
      linarith
  have hdiff : μ (E \ C) < μ (C \ E) := by
    change gaussianReal 0 v (E \ C) < gaussianReal 0 v (C \ E)
    rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv,
      ← hp.setLIntegral_comp_preimage (hc.diff he) (measurable_gaussianPDF _ _), hpre]
    apply setLIntegral_strict_mono (he.diff hc) hvol ((measurable_gaussianPDF _ _).comp hp.measurable)
    · rw [← gaussianReal_apply _ hv]; exact measure_ne_top _ _
    · apply ae_of_all
      intro x hx
      obtain ⟨hx, hn⟩ := hx
      change d-r ≤ x ∧ x ≤ d+r at hx
      change ¬ (-r ≤ x ∧ x ≤ r) at hn
      have hsq : (d-x)^2 < x^2 := by
        rcases lt_or_gt_of_ne hd with h | h
        · have hx' : x < -r := by
            by_contra! hh
            exact hn ⟨hh,by linarith [hx.2]⟩
          have : 2*x < d := by linarith [hx.2]
          nlinarith [mul_pos (neg_pos.mpr h) (sub_pos.mpr this)]
        · have hx' : r < x := by
            by_contra! hh
            exact hn ⟨by linarith [hx.1],hh⟩
          have : d < 2*x := by linarith [hx.1]
          nlinarith [mul_pos h (sub_pos.mpr this)]
      unfold gaussianPDF gaussianPDFReal
      have hv' : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply Real.exp_lt_exp.mpr
      simp only [sub_zero]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [← measure_inter_add_sdiff E hc, ← measure_inter_add_sdiff C he, inter_comm C E]
  exact ENNReal.add_lt_add_left (measure_ne_top _ _) hdiff

end OMA.P_mo_491049

open OMA.P_mo_491049

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_491049.main := by
  intro Ω mΩ P B hB a b
  haveI := hB.isGaussianProcess.isProbabilityMeasure
  let X := bridge B (1/3)
  let Y := bridge B (2/3)
  let U := X + Y
  let V := X - Y
  have hg : HasGaussianLaw (fun ω => (U ω,V ω)) P := by
    let I : Finset ℝ≥0 := {1/3,2/3,1}
    let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
      { toFun x := (x ⟨1/3,by simp [I]⟩ + x ⟨2/3,by simp [I]⟩ - x ⟨1,by simp [I]⟩,
        x ⟨1/3,by simp [I]⟩ - x ⟨2/3,by simp [I]⟩ + (1/3:ℝ)*x ⟨1,by simp [I]⟩)
        map_add' x y := by ext <;> simp <;> ring
        map_smul' c x := by ext <;> simp <;> ring }
    have heq : (fun ω => (U ω,V ω)) = fun ω => L (I.restrict (B · ω)) := by
      funext ω
      apply Prod.ext <;> norm_num [L, I, U, V, X, Y, bridge, Finset.restrict_def] <;> ring
    rw [heq]
    exact (hB.isGaussianProcess.hasGaussianLaw I).map_fun L
  have hl t := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hcov (s t : ℝ≥0) : cov[bridge B s, bridge B t;P] =
      (min s t : ℝ≥0) - (s:ℝ) * (min 1 t : ℝ≥0) - (t:ℝ) * (min s 1 : ℝ≥0) +
        (s:ℝ)*(t:ℝ) := by
    unfold bridge
    rw [covariance_fun_sub_fun_sub (hl s) ((hl 1).const_mul _) (hl t) ((hl 1).const_mul _)]
    simp_rw [covariance_const_mul_left,covariance_const_mul_right,hB.covariance_eval]
    simp
    ring
  have hxx : cov[X,X;P] = 2/9 := by dsimp [X]; rw [hcov]; norm_num
  have hyy : cov[Y,Y;P] = 2/9 := by dsimp [Y]; rw [hcov]; norm_num
  have hxy : cov[X,Y;P] = 1/9 := by dsimp [X,Y]; rw [hcov]; norm_num
  have hyx : cov[Y,X;P] = 1/9 := by rw [covariance_comm,hxy]
  have hx : MemLp X 2 P := (hl _).sub ((hl 1).const_mul _)
  have hy : MemLp Y 2 P := (hl _).sub ((hl 1).const_mul _)
  have hi : IndepFun U V P := hg.indepFun_of_covariance_eq_zero (by
    dsimp [U,V]
    rw [covariance_sub_right (hx.add hy) hx hy, covariance_add_left hx hy hx,
      covariance_add_left hx hy hy,hxx,hyy,hxy,hyx]; norm_num)
  have hm (t : ℝ≥0) : ∫ ω, bridge B t ω ∂P = 0 := by
    unfold bridge
    rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval 1).const_mul _),
      integral_const_mul,hB.integral_eval,hB.integral_eval]; ring
  have hu : P.map U = gaussianReal 0 (2/3) := by
    rw [hg.fst.map_eq_gaussianReal, ← covariance_self hg.fst.aemeasurable]
    dsimp [U]
    rw [covariance_add_left hx hy (hx.add hy), covariance_add_right hx hx hy,
      covariance_add_right hy hx hy,hxx,hyy,hxy,hyx,integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num))]
    change gaussianReal ((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) _ = _
    rw [show (∫ ω, X ω ∂P) = 0 from hm _,show (∫ ω, Y ω ∂P) = 0 from hm _]
    norm_num
    congr 1
    apply NNReal.eq
    norm_num [Real.coe_toNNReal']
  have hv : P.map V = gaussianReal 0 (2/9) := by
    rw [hg.snd.map_eq_gaussianReal, ← covariance_self hg.snd.aemeasurable]
    dsimp [V]
    rw [covariance_sub_sub hx hy hx hy,hxx,hyy,hxy,hyx,integral_sub (hx.integrable (by norm_num)) (hy.integrable (by norm_num))]
    change gaussianReal ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P) _ = _
    rw [show (∫ ω, X ω ∂P) = 0 from hm _,show (∫ ω, Y ω ∂P) = 0 from hm _]
    norm_num
    congr 1
    apply NNReal.eq
    norm_num [Real.coe_toNNReal']
  have hform (p q : ℝ) : bridgeProbability P B p q =
      ∫⁻ u, gaussianReal 0 (2/9) (Icc (u-2*q) (2*p-u)) ∂gaussianReal 0 (2/3) := by
    let S : Set (ℝ × ℝ) := {z | z.1-2*q ≤ z.2 ∧ z.2 ≤ 2*p-z.1}
    have hs : MeasurableSet S := by
      exact (measurableSet_le (f := fun z : ℝ × ℝ => z.1-2*q) (g := Prod.snd) (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (f := Prod.snd) (g := fun z : ℝ × ℝ => 2*p-z.1) (by fun_prop) (by fun_prop))
    have hpre : (fun ω => (U ω,V ω)) ⁻¹' S = {ω | X ω ≤ p ∧ Y ω ≤ q} := by
      ext ω
      simp [S,U,V]
      constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
    change bridgeProbability P B p q = ∫⁻ u, gaussianReal 0 (2/9) (Prod.mk u ⁻¹' S) ∂gaussianReal 0 (2/3)
    rw [← Measure.prod_apply hs, ← hu, ← hv, ← hi.map_prod_eq_prod_map_map hg.fst.aemeasurable hg.snd.aemeasurable,
      Measure.map_apply_of_aemeasurable hg.aemeasurable hs,hpre]
    rfl
  by_cases hab : a = b
  · subst b
    simp [show (a+a)/2 = a by ring]
  have hlt : bridgeProbability P B a b < bridgeProbability P B ((a+b)/2) ((a+b)/2) := by
    rw [hform,hform]
    apply lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := Iio (a+b))
    · apply Measurable.aemeasurable
      apply measurable_measure_prodMk_left (s := {z : ℝ × ℝ | z.1-2*((a+b)/2) ≤ z.2 ∧ z.2 ≤ 2*((a+b)/2)-z.1})
      exact (measurableSet_le (f := fun z : ℝ × ℝ => z.1-2*((a+b)/2)) (g := Prod.snd) (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (f := Prod.snd) (g := fun z : ℝ × ℝ => 2*((a+b)/2)-z.1) (by fun_prop) (by fun_prop))
    · rw [← hform]; exact measure_ne_top _ _
    · apply ae_of_all
      intro u
      by_cases h : u < a+b
      · exact (show _ < _ from by
          convert interval_lt (2/9) (by norm_num) (a-b) (a+b-u) (sub_ne_zero.mpr hab) (by linarith) using 2 <;> ring).le
      · by_cases he : u = a+b
        · subst u
          haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 2/9) (by norm_num)
          change gaussianReal 0 (2/9) (Icc (a+b-2*b) (2*a-(a+b))) ≤ _
          rw [show a+b-2*b = 2*a-(a+b) by ring, Icc_self, measure_singleton]
          exact bot_le
        · have hgt : a+b < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
          change gaussianReal 0 (2/9) (Icc (u-2*b) (2*a-u)) ≤ _
          rw [Icc_eq_empty_of_lt (show 2*a-u < u-2*b by linarith), measure_empty]
          exact bot_le
    · intro hz
      have hz' := gaussianReal_absolutelyContinuous' 0 (v := 2/3) (by norm_num) hz
      have := measure_mono_null (show Ioo (a+b-1) (a+b) ⊆ Iio (a+b) by intro x hx; exact hx.2) hz'
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
      linarith
    · apply ae_of_all
      intro u hu
      convert interval_lt (2/9) (by norm_num) (a-b) (a+b-u) (sub_ne_zero.mpr hab) (by exact sub_pos.mpr hu) using 2 <;> ring
  exact ⟨hlt.le, fun h => False.elim (hlt.ne h), fun h => False.elim (hab h)⟩
