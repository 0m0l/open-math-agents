import OMAStatements.S_mo_457951
import Mathlib

-- Problem: mo-457951
-- Upstream: https://mathoverflow.net/questions/457951
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory OMA.S_mo_457951
open scoped unitInterval

namespace OMA.Aux_mo_457951

lemma rotate (μ : Measure Path) [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    (g : Path → ℝ) (hg : ContDiff ℝ 1 g) (B : ℝ) (hb : 0 ≤ B)
    (h₁ : ∀ x, ‖g x‖ ≤ B) (h₂ : ∀ x, ‖fderiv ℝ g x‖ ≤ B) (t : I) :
    (∫ x, x t * g x ∂μ) =
      ∫ p, p.2 t * fderiv ℝ g p.1 p.2 ∂μ.prod μ := by
  let L : Path →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  let R := fun a : ℝ => ContinuousLinearMap.rotation (E := Path) a
  let f := fun p : Path × Path => L p.2 * g p.1
  let d := fun p : Path × Path => -L p.1 * g p.1 + L p.2 * fderiv ℝ g p.1 p.2
  have cf : Continuous f := (L.continuous.comp continuous_snd).mul
    (hg.continuous.comp continuous_fst)
  have cd : Continuous d := by
    have := hg.continuous
    have := hg.continuous_fderiv (by simp)
    unfold d
    fun_prop
  have diff (p : Path × Path) (a : ℝ) :
      HasDerivAt (fun b => f (R b p)) (d (R a p)) a := by
    have u := ((Real.hasDerivAt_cos a).smul_const p.1).add
      ((Real.hasDerivAt_sin a).smul_const p.2)
    have v := ((Real.hasDerivAt_sin a).neg.smul_const p.1).add
      ((Real.hasDerivAt_cos a).smul_const p.2)
    have w := (L.hasFDerivAt.comp_hasDerivAt a v).mul
      (((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt a u)
    simpa only [f, d, R, ContinuousLinearMap.rotation_apply, neg_smul, map_add,
      map_neg, neg_add, Function.comp_def, Pi.add_apply, Pi.neg_apply, Pi.mul_def] using w
  have hi : Integrable (fun x : Path => L x) μ :=
    L.integrable_comp IsGaussian.integrable_id
  have h0 (p : Path × Path) : R 0 p = p := by
    simp [R, ContinuousLinearMap.rotation_apply]
  have fi : Integrable (f ∘ R 0) (μ.prod μ) := by
    simp only [Function.comp_def, h0]
    exact (hi.comp_snd μ).mul_bdd (hg.continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => h₁ p.1)
  let M := fun p : Path × Path => ‖p.1‖ + ‖p.2‖
  have hm : MemLp M 2 (μ.prod μ) := by
    have h : MemLp id 2 μ := IsGaussian.memLp_two_id
    exact (h.norm.comp_fst μ).add (h.norm.comp_snd μ)
  have bound (p : Path × Path) (a : ℝ) :
      ‖d (R a p)‖ ≤ M p * B + (M p)^2 * B := by
    have aux (c e : ℝ) (hc' : |c| ≤ 1) (he : |e| ≤ 1) :
        ‖c • p.1 + e • p.2‖ ≤ M p := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc')
        (mul_le_of_le_one_left (norm_nonneg _) he)
    have hu : ‖(R a p).1‖ ≤ M p := aux _ _ (Real.abs_cos_le_one a) (Real.abs_sin_le_one a)
    have hv : ‖(R a p).2‖ ≤ M p :=
      aux _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one a) (Real.abs_cos_le_one a)
    unfold d
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_neg]
    apply add_le_add
    · exact mul_le_mul ((ContinuousMap.norm_coe_le_norm _ t).trans hu) (h₁ _)
        (norm_nonneg _) ((norm_nonneg _).trans hu)
    · rw [show M p ^ 2 * B = M p * (B * M p) by ring]
      exact mul_le_mul ((ContinuousMap.norm_coe_le_norm _ t).trans hv)
        (((fderiv ℝ g _).le_opNorm _).trans (mul_le_mul (h₂ _) hv (norm_nonneg _) hb))
        (norm_nonneg _) ((norm_nonneg _).trans hv)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a => f ∘ R a) (F' := fun a => d ∘ R a)
    (s := Set.univ) (Filter.univ_mem)
    (Filter.Eventually.of_forall fun a => (cf.comp (R a).continuous).aestronglyMeasurable)
    fi (cd.comp (R 0).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p a _ => bound p a)
    (((hm.integrable (by norm_num)).mul_const B).add (hm.integrable_sq.mul_const B))
    (Filter.Eventually.of_forall fun p a _ => diff p a)
  have eq (a : ℝ) : (∫ p, f (R a p) ∂μ.prod μ) = ∫ p, f p ∂μ.prod μ := by
    unfold R
    rw [← integral_map (R a).continuous.measurable.aemeasurable cf.aestronglyMeasurable,
      IsGaussian.map_rotation_eq_self (μ := μ) hc a]
  simp only [Function.comp_def, h0, eq] at H
  have z := H.2.unique (hasDerivAt_const (0 : ℝ) (∫ p, f p ∂μ.prod μ))
  have ha := hi.mul_bdd hg.continuous.aestronglyMeasurable (Filter.Eventually.of_forall h₁)
  have hn := (ha.comp_fst μ).neg
  simp only [d, neg_mul] at z
  have hp := H.1.sub hn
  simp only [d, Pi.sub_def, Pi.neg_apply, neg_mul, add_sub_cancel_left] at hp
  simp only [Pi.neg_def] at hn
  rw [integral_add hn hp, integral_neg, integral_prod _ (ha.comp_fst μ)] at z
  simpa [L] using (neg_add_eq_zero.mp z)

end OMA.Aux_mo_457951

theorem OMA.solution : type_of% @OMA.S_mo_457951.main := by
  intro μ inst hc g hg k hk B hb hgB hdB hkB hd t
  rw [OMA.Aux_mo_457951.rotate μ hc g hg B hb hgB hdB t]
  let F := fun (p : Path × Path) (s : I) => k (p.1, s) * (p.2 t * p.2 s)
  have hi : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    have h : MemLp id 2 μ := IsGaussian.memLp_two_id
    refine (((h.norm.integrable_sq.comp_snd μ).comp_fst (volume : Measure I)).const_mul B).mono'
      (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall ?_)
    · unfold Function.uncurry F
      fun_prop
    · intro p
      simp only [Function.uncurry, F, norm_mul, id_eq, sq]
      exact mul_le_mul (hkB _) (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _)
        (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (norm_nonneg _))
        (by positivity) hb
  have he (s : I) : (∫ x : Path, x s ∂μ) = 0 := by
    have h := IsGaussian.integral_dual (μ := μ) (ContinuousMap.evalCLM ℝ s (M := ℝ))
    rw [hc, map_zero] at h
    exact h
  calc
    _ = ∫ p, ∫ s, F p s ∂volume ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hd, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      unfold F
      ring
    _ = _ := by
      rw [integral_integral_swap (f := F) hi]
      apply integral_congr_ae
      filter_upwards with s
      unfold F covariance
      simp only [he, sub_zero]
      rw [integral_prod_mul (fun x : Path => k (x, s)) (fun y : Path => y t * y s), mul_comm]
