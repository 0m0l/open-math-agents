import OMAReductions.R_mo_501693_R1
import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Matrix

namespace OMA.GaussianMaximum

open OMA.S_mo_501693

private lemma uniform_cdf (M : ℕ → Measure ℝ) (μ : Measure ℝ)
    (hcont : Continuous (cdf μ))
    (hpoint : ∀ t, Tendsto (fun n => cdf (M n) t) atTop (𝓝 (cdf μ t)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |cdf (M n) t - cdf μ t| < ε := by
  classical
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, ha⟩ := (eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually
    (gt_mem_nhds hδ)))
  obtain ⟨b, hb⟩ := (eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually
    (lt_mem_nhds (show 1 - δ < (1 : ℝ) by linarith))))
  have near (x : ℝ) : ∃ r > 0, ∀ y, dist y x < r → |cdf μ y - cdf μ x| < δ := by
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hcont.continuousAt δ hδ
    exact ⟨r, hr, fun y hy => by simpa only [Real.dist_eq] using h hy⟩
  choose r hr hnear using near
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : ℝ => Ioo (x - r x / 2) (x + r x / 2)) (fun _ => isOpen_Ioo) (by
      intro x _
      exact mem_iUnion.2 ⟨x, by have := hr x; constructor <;> linarith⟩)
  have close (x : ℝ) : ∀ᶠ n in atTop, |cdf (M n) x - cdf μ x| < δ := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hpoint x) δ hδ
  filter_upwards [close a, close b, (eventually_all_finset s).2 (fun x _ =>
    (close (x - r x / 2)).and (close (x + r x / 2)))] with n hna hnb hsn t
  rw [abs_lt] at hna hnb ⊢
  by_cases ht : t ≤ a
  · have h₁ := (monotone_cdf (M n)) ht
    have h₂ := ha t ht
    have h₃ := ha a le_rfl
    have h₄ := cdf_nonneg (M n) t
    have h₅ := cdf_nonneg μ t
    dsimp [δ] at *
    constructor <;> linarith
  by_cases ht' : b ≤ t
  · have h₁ := (monotone_cdf (M n)) ht'
    have h₂ := hb t ht'
    have h₃ := hb b le_rfl
    have h₄ := cdf_le_one (M n) t
    have h₅ := cdf_le_one μ t
    dsimp [δ] at *
    constructor <;> linarith
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hs (show t ∈ Icc a b from ⟨le_of_not_ge ht, le_of_not_ge ht'⟩))
  obtain ⟨hxs, hxt⟩ := mem_iUnion.1 hx
  have h₁ := (monotone_cdf (M n)) hxt.1.le
  have h₂ := (monotone_cdf (M n)) hxt.2.le
  have hrad := hr x
  have h₃ := hnear x (x - r x / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h₄ := hnear x (x + r x / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h₅ := hnear x t (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hxt.1, hxt.2])
  obtain ⟨h₆, h₇⟩ := hsn x hxs
  rw [abs_lt] at h₃ h₄ h₅ h₆ h₇
  dsimp [δ] at *
  constructor <;> linarith

private lemma continuous_cdf_of_singletons (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, μ {t} = 0) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  apply ((monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim).2
  rw [(cdf μ).rightLim_eq]
  have hz : ENNReal.ofReal (cdf μ t - Function.leftLim (cdf μ) t) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, h]
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz))

private lemma maximum_atomless {d : ℕ} [NeZero d] {S : Cov d}
    (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) (t : ℝ) :
    ((multivariateGaussian (0 : Vec d) S).map
      (fun x : Vec d => absoluteMaximum (fun i => x i))) {t} = 0 := by
  have hcont : Continuous (fun x : Vec d => absoluteMaximum (fun i => x i)) := by
    unfold absoluteMaximum
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [Measure.map_apply hcont.measurable (measurableSet_singleton t)]
  have hzero (i : Fin d) (a : ℝ) :
      multivariateGaussian (0 : Vec d) S ((fun x : Vec d => x i) ⁻¹' {a}) = 0 := by
    have hmap := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : Vec d)) hS (i := i)).map_eq
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton a), hmap, hdiag i]
    have : NullSingletonClass (gaussianReal ((0 : Vec d) i) (1 : ℝ).toNNReal) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton a
  let A (i : Fin d) := ((fun x : Vec d => x i) ⁻¹' {t}) ∪
    ((fun x : Vec d => x i) ⁻¹' {-t})
  have hnull : multivariateGaussian (0 : Vec d) S (⋃ i, A i) = 0 := by
    exact measure_iUnion_null (fun i => measure_union_null (hzero i t) (hzero i (-t)))
  apply measure_mono_null _ hnull
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    (fun i => |x i|)
  have hix : |x i| = t := hi.symm.trans hx
  refine mem_iUnion.2 ⟨i, ?_⟩
  rcases le_or_gt 0 (x i) with h | h
  · exact Or.inl (by rwa [abs_of_nonneg h] at hix)
  · exact Or.inr (by rw [abs_of_neg h] at hix; exact (eq_neg_iff_add_eq_zero.2 (by linarith : x i + t = 0)))

private noncomputable def gaussianProbability {d : ℕ} (A : Cov d) : ProbabilityMeasure (Vec d) :=
  ⟨multivariateGaussian (0 : Vec d) A, inferInstance⟩

private lemma weak_gaussian {d : ℕ} {S : Cov d} {T : ℕ → Cov d}
    (hS : S.PosSemidef) (hT : ∀ n, (T n).PosSemidef)
    (hlim : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (S i j))) :
    Tendsto (fun n => gaussianProbability (T n)) atTop (𝓝 (gaussianProbability S)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro x
  simp only [gaussianProbability, ProbabilityMeasure.coe_mk, charFun_multivariateGaussian (hT _),
    charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hx : Tendsto (fun n => (x ⬝ᵥ (T n) *ᵥ x : ℝ)) atTop (𝓝 (x ⬝ᵥ S *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hlim i j).mul_const _)
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hx).div_const 2).neg)

end OMA.GaussianMaximum

open OMA.S_mo_501693 OMA.GaussianMaximum in
theorem OMA.solution : OMA.R_mo_501693_R1.H2 := by
  intro d hd S T hS hdiag hT hlim ε hε
  let f (x : Vec d) := absoluteMaximum (fun i => x i)
  have hf : Continuous f := Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  let M (A : Cov d) : ProbabilityMeasure ℝ :=
    (gaussianProbability A).map hf.measurable.aemeasurable
  have hweak : Tendsto (fun n => M (T n)) atTop (𝓝 (M S)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (weak_gaussian hS hT hlim) hf
  have hatom (t : ℝ) : (M S : Measure ℝ) {t} = 0 := maximum_atomless hS hdiag t
  have hpoint (t : ℝ) :
      Tendsto (fun n => cdf (M (T n) : Measure ℝ) t) atTop (𝓝 (cdf (M S : Measure ℝ) t)) := by
    simp only [cdf_eq_real, measureReal_def]
    have hfront : (M S : Measure ℝ) (frontier (Iic t)) = 0 := by
      rw [frontier_Iic, hatom]
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp
  exact uniform_cdf (fun n => M (T n)) (M S) (continuous_cdf_of_singletons _ hatom) hpoint ε hε
