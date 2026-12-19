import OMAStatements.S_mo_98887

/-!
The reverse triangle inequality on the time cells bounds the error of left-endpoint
sampling. Disintegration lifts every joint grid law to a joint law of the paths.
For constant coefficients, the centered second moments bound every coupling from
below, and a shared reference path gives equality, as suggested by Dan.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace MO98887

noncomputable section

open OMA.S_mo_98887

noncomputable local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

private lemma eval_meas (t : ℝ) : Measurable (fun f : Path => f t) :=
  (continuous_eval_const t).measurable

private lemma eval_joint_meas : Measurable (fun z : Path × ℝ => z.1 z.2) :=
  continuous_eval.measurable

private abbrev Coupling {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (γ : Measure (X × X)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

private lemma prod_coupling {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Coupling μ ν (μ.prod ν) :=
  ⟨inferInstance, by simp, by simp⟩

/-- The upper bound from an admissible coupling, adapted from `transportCost_le_of_coupling` in mo-465929.lean. -/
private lemma transport_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {k : X × X → ℝ} (hk : ∀ z, 0 ≤ k z) {γ : Measure (X × X)}
    (hγ : Coupling μ ν γ) (hi : Integrable k γ) :
    transport μ ν k ≤ Real.sqrt (∫ z, k z ∂γ) := by
  apply Real.sqrt_le_sqrt
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨ρ, _, _, _, _, rfl⟩; exact integral_nonneg hk⟩
  · exact ⟨γ, hγ.1, hγ.2.1, hγ.2.2, hi, rfl⟩

private lemma le_transport {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {k : X × X → ℝ} (hk : ∀ z, 0 ≤ k z) {γ₀ : Measure (X × X)}
    (hγ₀ : Coupling μ ν γ₀) (hi₀ : Integrable k γ₀) {a : ℝ}
    (h : ∀ γ, Coupling μ ν γ → Integrable k γ → a ≤ Real.sqrt (∫ z, k z ∂γ)) :
    a ≤ transport μ ν k := by
  by_cases ha : 0 ≤ a
  · apply Real.le_sqrt_of_sq_le
    apply le_csInf
    · exact ⟨_, γ₀, hγ₀.1, hγ₀.2.1, hγ₀.2.2, hi₀, rfl⟩
    · rintro _ ⟨γ, hp, h₁, h₂, hi, rfl⟩
      exact (Real.le_sqrt ha (integral_nonneg hk)).1 (h γ ⟨hp, h₁, h₂⟩ hi)
  · exact (le_of_not_ge ha).trans (Real.sqrt_nonneg _)

private lemma memLp_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi

private lemma norm_toLp_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma sqrt_sq_sub_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |Real.sqrt (∫ x, f x ^ 2 ∂μ) - Real.sqrt (∫ x, g x ^ 2 ∂μ)| ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
  change |Real.sqrt (∫ x, f x ^ 2 ∂μ) - Real.sqrt (∫ x, g x ^ 2 ∂μ)| ≤
    Real.sqrt (∫ x, (f - g) x ^ 2 ∂μ)
  rw [← norm_toLp_square hf, ← norm_toLp_square hg,
    ← norm_toLp_square (hf.sub hg), MemLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

private lemma sqrt_sq_sub_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  change Real.sqrt (∫ x, (f - g) x ^ 2 ∂μ) ≤
    Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ)
  rw [← norm_toLp_square hf, ← norm_toLp_square hg,
    ← norm_toLp_square (hf.sub hg), MemLp.toLp_sub]
  exact norm_sub_le _ _

private lemma sq_sub_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x)^2 ∂μ) ≤ 2 * ((∫ x, f x^2 ∂μ) + ∫ x, g x^2 ∂μ) := by
  have h : Integrable (fun x => 2 * (f x^2 + g x^2)) μ :=
    (hf.integrable_sq.add hg.integrable_sq).const_mul 2
  calc
    _ ≤ ∫ x, 2 * (f x^2 + g x^2) ∂μ :=
      integral_mono (hf.sub hg).integrable_sq h (fun x => by
        change (f x - g x)^2 ≤ _
        nlinarith [sq_nonneg (f x + g x)])
    _ = _ := by rw [integral_const_mul, integral_add hf.integrable_sq hg.integrable_sq]

private lemma integrable_prod_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {F : X × Y → ℝ}
    (hF : Measurable F) {U : X → ℝ} (hU : Integrable U μ)
    (h : ∀ᵐ t ∂μ, Integrable (fun z => F (t,z)^2) ν ∧ (∫ z, F (t,z)^2 ∂ν) ≤ U t) :
    Integrable (fun z => F z ^ 2) (μ.prod ν) := by
  have hm := (hF.pow_const 2).aestronglyMeasurable (μ := μ.prod ν)
  apply (integrable_prod_iff hm).2
  refine ⟨h.mono fun _ ht => ht.1, hU.mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [h] with t ht
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact ht.2

private def pathDiff (z : ℝ × (Path × Path)) : ℝ := z.2.1 z.1 - z.2.2 z.1

private lemma pathDiff_meas : Measurable pathDiff :=
  (eval_joint_meas.comp (measurable_fst.comp measurable_snd |>.prodMk measurable_fst)).sub
    (eval_joint_meas.comp (measurable_snd.comp measurable_snd |>.prodMk measurable_fst))

private lemma pathCost_nonneg {T : ℝ} (hT : 0 ≤ T) (z : Path × Path) :
    0 ≤ pathCost T z := by
  rw [pathCost, intervalIntegral.integral_of_le hT]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma path_fubini {T : ℝ} (hT : 0 ≤ T) (γ : Measure (Path × Path)) [SFinite γ]
    {U : ℝ → ℝ} (hU : IntegrableOn U (Ioc 0 T))
    (h : ∀ t ∈ Ioc 0 T, Integrable (fun z : Path × Path => (z.1 t - z.2 t)^2) γ ∧
      (∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ≤ U t) :
    Integrable (pathCost T) γ ∧
      (∫ z, pathCost T z ∂γ) = (∫ t in Ioc 0 T, ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ∧
      IntegrableOn (fun t => ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) (Ioc 0 T) := by
  let M := volume.restrict (Ioc (0 : ℝ) T)
  have hp : Integrable (fun z => pathDiff z ^ 2) (M.prod γ) :=
    integrable_prod_sq pathDiff_meas hU ((ae_restrict_mem measurableSet_Ioc).mono h)
  have he : pathCost T = fun z => ∫ t in Ioc 0 T, pathDiff (t,z)^2 := by
    funext z
    exact intervalIntegral.integral_of_le hT
  refine ⟨he ▸ hp.integral_prod_right, ?_, hp.integral_prod_left⟩
  rw [he, ← integral_prod_symm _ hp, integral_prod _ hp]
  rfl

/-! ### Constant coefficients -/

private def affinePath (x b σ : ℝ) (f : Path) : Path :=
  ⟨fun t => x + b * t + σ * f t, by fun_prop⟩

private lemma affinePath_meas (x b σ : ℝ) : Measurable (affinePath x b σ) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : Path × ℝ => x + b * z.2 + σ * z.1 z.2)
  exact (continuous_const.add (continuous_const.mul continuous_snd)).add
    (continuous_const.mul continuous_eval)

private abbrev ReferenceMoments (T : ℝ) (W : Measure Path) :=
  ∀ t ∈ Icc 0 T, Integrable (fun f : Path => (f t)^2) W ∧
    (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t)^2 ∂W) = t

private lemma centered_moments {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {W : Measure Path} {F : Ω → Path} (hF : Measurable F)
    (x b σ t : ℝ) (hLaw : ρ.map F = constantLaw W x b σ)
    (hi : Integrable (fun f : Path => (f t)^2) W)
    (hm : (∫ f : Path, f t ∂W) = 0) (hs : (∫ f : Path, (f t)^2 ∂W) = t) :
    MemLp (fun z => F z t - (x + b*t)) 2 ρ ∧
    (∫ z, F z t - (x + b*t) ∂ρ) = 0 ∧
    (∫ z, (F z t - (x + b*t))^2 ∂ρ) = σ^2*t := by
  let g : Path → ℝ := fun f => f t - (x + b*t)
  have hg : Measurable g := (eval_meas t).sub measurable_const
  have hv : Measurable (fun f : Path => σ * f t) := measurable_const.mul (eval_meas t)
  have hmap : ρ.map (g ∘ F) = W.map (fun f : Path => σ * f t) := by
    rw [← Measure.map_map hg hF, hLaw]
    change (W.map (affinePath x b σ)).map g = _
    rw [Measure.map_map hg (affinePath_meas x b σ)]
    congr 1
    funext f
    simp [g, affinePath]
  have hvLp := (memLp_square (eval_meas t) hi).const_mul σ
  have hmapLp : MemLp (fun r : ℝ => r) 2 (ρ.map (g ∘ F)) := by
    rw [hmap]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hv.aemeasurable).2 hvLp
  refine ⟨(memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (hg.comp hF).aemeasurable).1 hmapLp, ?_, ?_⟩
  · change (∫ z, (g ∘ F) z ∂ρ) = 0
    rw [← integral_map (hg.comp hF).aemeasurable (f := fun r : ℝ => r)
      measurable_id.aestronglyMeasurable, hmap,
      integral_map hv.aemeasurable (f := fun r : ℝ => r) measurable_id.aestronglyMeasurable,
      integral_const_mul, hm, mul_zero]
  · change (∫ z, ((g ∘ F) z)^2 ∂ρ) = σ^2*t
    have h2 : Measurable (fun r : ℝ => r^2) := measurable_id.pow_const 2
    rw [← integral_map (hg.comp hF).aemeasurable h2.aestronglyMeasurable, hmap,
      integral_map hv.aemeasurable h2.aestronglyMeasurable]
    calc
      (∫ f : Path, (σ * f t)^2 ∂W) = ∫ f : Path, σ^2 * (f t)^2 ∂W :=
        integral_congr_ae (ae_of_all _ fun f => mul_pow _ _ _)
      _ = σ^2*t := by rw [integral_const_mul, hs]

private lemma shift_square {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : MemLp f 2 ρ)
    (hm : (∫ z, f z ∂ρ) = 0) (a : ℝ) :
    (∫ z, (a + f z)^2 ∂ρ) = a^2 + ∫ z, (f z)^2 ∂ρ := by
  have hi := (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul (2*a)
  have he : (fun z => (a + f z)^2) = fun z => (a^2 + (2*a) * f z) + (f z)^2 := by
    funext z
    ring
  have hi' : Integrable (fun z => a^2 + (2*a) * f z) ρ := (integrable_const _).add hi
  rw [he, integral_add hi' hf.integrable_sq,
    integral_add (integrable_const (a^2)) hi, integral_const_mul, hm, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

private lemma centered_sub_lower {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 ρ) (hv : MemLp v 2 ρ)
    {σ τ t : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hm₁ : (∫ z, (u z)^2 ∂ρ) = σ^2*t) (hm₂ : (∫ z, (v z)^2 ∂ρ) = τ^2*t) :
    (σ - τ)^2*t ≤ ∫ z, (u z - v z)^2 ∂ρ := by
  have hb := sqrt_sq_sub_bound hu hv
  rw [hm₁, hm₂, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_mul (sq_nonneg τ),
    Real.sqrt_sq hσ, Real.sqrt_sq hτ] at hb
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hs
  rwa [← sub_mul, mul_pow, Real.sq_sqrt ht] at hs

private lemma constant_formula {T : ℝ} {W : Measure Path} [IsProbabilityMeasure W]
    (hT : 0 < T) (hW : ReferenceMoments T W)
    (x y b c σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ((x - y) + (b - c) * t)^2 + (σ - τ)^2*t) := by
  let a : ℝ → ℝ := fun t => (x - y) + (b - c)*t
  let R : ℝ → ℝ := fun t => (a t)^2 + (σ - τ)^2*t
  let U : ℝ → ℝ := fun t => (a t)^2 + 2*(σ^2*t + τ^2*t)
  have hU : IntegrableOn U (Ioc 0 T) :=
    (show Continuous U by dsimp [U, a]; fun_prop).integrableOn_Ioc
  have hR : IntegrableOn R (Ioc 0 T) :=
    (show Continuous R by dsimp [R, a]; fun_prop).integrableOn_Ioc
  have hcoupled : ∀ γ, Coupling (constantLaw W x b σ) (constantLaw W y c τ) γ →
      Integrable (pathCost T) γ ∧
      (∫ z, pathCost T z ∂γ) = (∫ t in Ioc 0 T, ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ∧
      IntegrableOn (fun t => ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, R t ≤ ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ := by
    intro γ hγ
    let _ := hγ.1
    have hslice : ∀ t ∈ Icc 0 T,
        Integrable (fun z : Path × Path => (z.1 t - z.2 t)^2) γ ∧
        (∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ≤ U t ∧
        R t ≤ ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ := by
      intro t ht
      obtain ⟨hi, hm, hs⟩ := hW t ht
      obtain ⟨hu, hu₀, hu₂⟩ := centered_moments measurable_fst x b σ t hγ.2.1 hi hm hs
      obtain ⟨hv, hv₀, hv₂⟩ := centered_moments measurable_snd y c τ t hγ.2.2 hi hm hs
      let u : Path × Path → ℝ := fun z => z.1 t - (x + b*t)
      let v : Path × Path → ℝ := fun z => z.2 t - (y + c*t)
      have he (z : Path × Path) : z.1 t - z.2 t = a t + (u - v) z := by
        dsimp [a, u, v]
        ring
      have hd : MemLp (u-v) 2 γ := hu.sub hv
      have hm' : (∫ z, (u-v) z ∂γ) = 0 := by
        change (∫ z, u z - v z ∂γ) = 0
        rw [integral_sub (hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          (hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)), hu₀, hv₀, sub_self]
      simp only [he]
      refine ⟨((memLp_const (a t)).add hd).integrable_sq, ?_, ?_⟩
      · rw [shift_square hd hm' (a t)]
        have hb := sq_sub_moment hu hv
        rw [hu₂, hv₂] at hb
        exact add_le_add_right hb ((a t)^2)
      · rw [shift_square hd hm' (a t)]
        exact add_le_add_right (centered_sub_lower hu hv hσ hτ ht.1 hu₂ hv₂) ((a t)^2)
    have h := path_fubini hT.le γ hU (fun t ht => ⟨(hslice t (Ioc_subset_Icc_self ht)).1,
      (hslice t (Ioc_subset_Icc_self ht)).2.1⟩)
    exact ⟨h.1, h.2.1, h.2.2, fun t ht => (hslice t ht).2.2⟩
  let S : Path → Path × Path := fun f => (affinePath x b σ f, affinePath y c τ f)
  have hS : Measurable S := (affinePath_meas x b σ).prodMk (affinePath_meas y c τ)
  let γ₀ := W.map S
  have hγ₀ : Coupling (constantLaw W x b σ) (constantLaw W y c τ) γ₀ := by
    refine ⟨Measure.isProbabilityMeasure_map hS.aemeasurable, ?_, ?_⟩
    · rw [show γ₀ = W.map S from rfl, Measure.map_map measurable_fst hS]
      rfl
    · rw [show γ₀ = W.map S from rfl, Measure.map_map measurable_snd hS]
      rfl
  obtain ⟨hi₀, hf₀, _⟩ := hcoupled γ₀ hγ₀
  have hsync : (∫ z, pathCost T z ∂γ₀) = ∫ t in Ioc 0 T, R t := by
    rw [hf₀]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    obtain ⟨hi, hm, hs⟩ := hW t (Ioc_subset_Icc_self ht)
    have hmeas : Measurable (fun z : Path × Path => (z.1 t - z.2 t)^2) :=
      (((eval_meas t).comp measurable_fst).sub
        ((eval_meas t).comp measurable_snd)).pow_const 2
    rw [show γ₀ = W.map S from rfl, integral_map hS.aemeasurable hmeas.aestronglyMeasurable]
    change (∫ f : Path, ((x + b*t + σ*f t) - (y + c*t + τ*f t))^2 ∂W) = R t
    have he (f : Path) : (x + b*t + σ*f t) - (y + c*t + τ*f t) =
        a t + (σ - τ)*f t := by dsimp [a]; ring
    simp_rw [he]
    rw [shift_square ((memLp_square (eval_meas t) hi).const_mul (σ - τ))
      (by rw [integral_const_mul, hm, mul_zero])]
    simp only [mul_pow, integral_const_mul, hs, R]
  have hrewrite : (∫ t in (0 : ℝ)..T, ((x-y)+(b-c)*t)^2 + (σ-τ)^2*t) =
      ∫ t in Ioc 0 T, R t := intervalIntegral.integral_of_le hT.le
  rw [hrewrite]
  apply le_antisymm
  · rw [← hsync]
    exact transport_le (pathCost_nonneg hT.le) hγ₀ hi₀
  · apply le_transport (pathCost_nonneg hT.le) hγ₀ hi₀
    intro γ hγ _
    obtain ⟨_, hf, hi, hl⟩ := hcoupled γ hγ
    rw [hf]
    apply Real.sqrt_le_sqrt
    apply integral_mono_ae hR hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hl t (Ioc_subset_Icc_self ht)

/-! ### Grid couplings -/

private def gridTime (T : ℝ) (n k : ℕ) : ℝ := k * T / n

private lemma gridTime_zero (T : ℝ) (n : ℕ) : gridTime T n 0 = 0 := by
  simp [gridTime]

private lemma gridTime_end (T : ℝ) {n : ℕ} (hn : 0 < n) : gridTime T n n = T := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [gridTime, mul_comm (n : ℝ), hne]

private lemma gridTime_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (gridTime T n) :=
  fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT)
    (Nat.cast_nonneg _)

private lemma gridTime_step (T : ℝ) (n k : ℕ) :
    gridTime T n (k+1) - gridTime T n k = T/n := by
  simp only [gridTime, Nat.cast_add, Nat.cast_one]
  ring

private lemma grid_node_mem {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    gridTime T n k ∈ Icc 0 T := by
  exact ⟨by unfold gridTime; positivity, (gridTime_mono hT n hk).trans_eq (gridTime_end T hn)⟩

private lemma grid_cell_subset {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    Ioc (gridTime T n i) (gridTime T n (i+1 : ℕ)) ⊆ Ioc 0 T :=
  Ioc_subset_Ioc (grid_node_mem hT hn i.isLt.le).1
    (grid_node_mem hT hn (Nat.succ_le_of_lt i.isLt)).2

private def gridEval (T : ℝ) (n : ℕ) (f : Path) (i : Fin n) : ℝ := f (gridTime T n i)

private lemma gridEval_meas (T : ℝ) (n : ℕ) : Measurable (gridEval T n) :=
  measurable_pi_lambda _ (fun i => eval_meas (gridTime T n i))

private lemma gridCost_meas (T : ℝ) (n : ℕ) : Measurable (gridCost T n) := by
  unfold gridCost
  fun_prop

private lemma gridCost_nonneg {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ gridCost T n z := by
  unfold gridCost
  positivity

private lemma map_coupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {γ : Measure (X × X)} (hγ : Coupling μ ν γ)
    {E : X → Y} (hE : Measurable E) :
    Coupling (μ.map E) (ν.map E) (γ.map (Prod.map E E)) := by
  let _ := hγ.1
  refine ⟨Measure.isProbabilityMeasure_map (hE.prodMap hE).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (hE.prodMap hE)]
    change γ.map (E ∘ Prod.fst) = _
    rw [← Measure.map_map hE measurable_fst, hγ.2.1]
  · rw [Measure.map_map measurable_snd (hE.prodMap hE)]
    change γ.map (E ∘ Prod.snd) = _
    rw [← Measure.map_map hE measurable_snd, hγ.2.2]

/-- Disintegrating a graph law leaves the conditional laws on the fibers,
adapted from `joint_law_eq` in mo-392601.lean. -/
private lemma condDistrib_fiber {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {E : X → Y} (hE : Measurable E) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ᵐ q ∂μ.map E, (condDistrib id E μ q).map E = Measure.dirac q := by
  have hgraph : ∀ᵐ z ∂μ.map (fun x => (E x, id x)), E z.2 = z.1 :=
    (ae_map_iff (hE.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hE.comp measurable_snd) measurable_fst)).2
        (ae_of_all _ fun _ => rfl)
  rw [← compProd_map_condDistrib (X := E) (Y := id) (μ := μ) aemeasurable_id] at hgraph
  filter_upwards [Measure.ae_ae_of_ae_compProd hgraph] with q hq
  exact (Measure.map_congr hq).trans (by simp)

private lemma lift_coupling {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {E : X → Y} (hE : Measurable E) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure (Y × Y)}
    (hρ : Coupling (μ.map E) (ν.map E) ρ) :
    ∃ γ, Coupling μ ν γ ∧ γ.map (Prod.map E E) = ρ := by
  let _ := hρ.1
  let κ := condDistrib id E μ
  let η := condDistrib id E ν
  let K := κ ∥ₖ η
  let γ := K ∘ₘ ρ
  have hfst : γ.map Prod.fst = κ ∘ₘ (ρ.map Prod.fst) := by
    apply Measure.ext
    intro S hS
    rw [show γ = K ∘ₘ ρ from rfl, Measure.map_comp ρ K measurable_fst,
      Measure.bind_apply hS (Kernel.aemeasurable _), Measure.bind_apply hS κ.aemeasurable,
      lintegral_map (κ.measurable_coe hS) measurable_fst]
    apply lintegral_congr
    intro q
    rw [Kernel.map_apply K measurable_fst, show K = κ ∥ₖ η from rfl,
      Kernel.parallelComp_apply]
    exact
      congrArg (fun m : Measure X => m S) (Measure.fst_prod (μ := κ q.1) (ν := η q.2))
  have hsnd : γ.map Prod.snd = η ∘ₘ (ρ.map Prod.snd) := by
    apply Measure.ext
    intro S hS
    rw [show γ = K ∘ₘ ρ from rfl, Measure.map_comp ρ K measurable_snd,
      Measure.bind_apply hS (Kernel.aemeasurable _), Measure.bind_apply hS η.aemeasurable,
      lintegral_map (η.measurable_coe hS) measurable_snd]
    apply lintegral_congr
    intro q
    rw [Kernel.map_apply K measurable_snd, show K = κ ∥ₖ η from rfl,
      Kernel.parallelComp_apply]
    exact
      congrArg (fun m : Measure X => m S) (Measure.snd_prod (μ := κ q.1) (ν := η q.2))
  refine ⟨γ, ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · rw [hfst, hρ.2.1]
    exact (condDistrib_comp_map hE.aemeasurable aemeasurable_id).trans Measure.map_id
  · rw [hsnd, hρ.2.2]
    exact (condDistrib_comp_map hE.aemeasurable aemeasurable_id).trans Measure.map_id
  · have hκ := condDistrib_fiber hE μ
    have hη := condDistrib_fiber hE ν
    rw [← hρ.2.1] at hκ
    rw [← hρ.2.2] at hη
    have hq₁ := ae_of_ae_map measurable_fst.aemeasurable hκ
    have hq₂ := ae_of_ae_map measurable_snd.aemeasurable hη
    have hq : ∀ᵐ q ∂ρ, K.map (Prod.map E E) q = Kernel.id q := by
      filter_upwards [hq₁, hq₂] with q h₁ h₂
      change (κ ∥ₖ η).map (Prod.map E E) q = _
      rw [Kernel.map_apply _ (hE.prodMap hE), Kernel.parallelComp_apply,
        ← Measure.map_prod_map _ _ hE hE]
      change ((condDistrib id E μ q.1).map E).prod ((condDistrib id E ν q.2).map E) = _
      rw [h₁, h₂, Measure.dirac_prod_dirac, Kernel.id_apply]
    rw [show γ = K ∘ₘ ρ from rfl, Measure.map_comp ρ K (hE.prodMap hE),
      Measure.comp_congr hq]
    simp [Kernel.id, Measure.deterministic_comp_eq_map]

/-! ### Mean-square error on the time cells -/

private abbrev Cell (T : ℝ) (n : ℕ) (i : Fin n) :=
  Ioc (gridTime T n i) (gridTime T n (i+1 : ℕ))

private abbrev Tagged (n : ℕ) (Ω : Type*) := (Fin n × ℝ) × Ω

private def tag {Ω : Type*} {n : ℕ} (i : Fin n) (z : ℝ × Ω) : Tagged n Ω :=
  ((i,z.1),z.2)

private lemma tag_meas {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (i : Fin n) :
    Measurable (tag (Ω := Ω) i) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

private abbrev cellMeasure {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (n : ℕ)
    (γ : Measure Ω) (i : Fin n) : Measure (ℝ × Ω) :=
  (volume.restrict (Cell T n i)).prod γ

private def taggedMeasure {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (n : ℕ)
    (γ : Measure Ω) : Measure (Tagged n Ω) :=
  ∑ i : Fin n, (cellMeasure T n γ i).map (tag i)

private lemma cell_integrable {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {n : ℕ} {γ : Measure Ω} [SFinite γ]
    {F : Tagged n Ω → ℝ} (hF : Measurable F) (i : Fin n)
    {U : ℝ → ℝ} (hU : IntegrableOn U (Cell T n i))
    (h : ∀ t ∈ Cell T n i, Integrable (fun z => F ((i,t),z)^2) γ ∧
      (∫ z, F ((i,t),z)^2 ∂γ) ≤ U t) :
    Integrable (fun z => F (tag i z)^2) (cellMeasure T n γ i) :=
  integrable_prod_sq (hF.comp (tag_meas i)) hU ((ae_restrict_mem measurableSet_Ioc).mono h)

private lemma tagged_energy {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {n : ℕ} {γ : Measure Ω} [SFinite γ] (hT : 0 ≤ T)
    {F : Tagged n Ω → ℝ} (hF : Measurable F)
    (h : ∀ i, Integrable (fun z => F (tag i z)^2) (cellMeasure T n γ i)) :
    MemLp F 2 (taggedMeasure T n γ) ∧
      (∫ z, F z^2 ∂taggedMeasure T n γ) =
        ∑ i : Fin n, ∫ t in gridTime T n i..gridTime T n (i+1 : ℕ), ∫ z, F ((i,t),z)^2 ∂γ := by
  have hm i : Integrable (fun z => F z^2) ((cellMeasure T n γ i).map (tag i)) :=
    (integrable_map_measure (hF.pow_const 2).aestronglyMeasurable (tag_meas i).aemeasurable).2 (h i)
  refine ⟨memLp_square hF (integrable_finsetSum_measure.2 fun i _ => hm i), ?_⟩
  rw [taggedMeasure, integral_finsetSum_measure (fun i _ => hm i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (tag_meas i).aemeasurable (hF.pow_const 2).aestronglyMeasurable,
    integral_prod _ (h i)]
  exact (intervalIntegral.integral_of_le (gridTime_mono hT n (Nat.le_succ (i : ℕ)))).symm

private def timeValue {Ω : Type*} {n : ℕ} (p : Ω → Path) (z : Tagged n Ω) : ℝ :=
  p z.2 z.1.2

private def nodeValue {Ω : Type*} (T : ℝ) {n : ℕ} (p : Ω → Path) (z : Tagged n Ω) : ℝ :=
  p z.2 (gridTime T n z.1.1)

private lemma timeValue_meas {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {p : Ω → Path}
    (hp : Measurable p) : Measurable (timeValue (n := n) p) :=
  eval_joint_meas.comp ((hp.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

private lemma nodeValue_meas {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {n : ℕ} {p : Ω → Path}
    (hp : Measurable p) : Measurable (nodeValue T (n := n) p) :=
  eval_joint_meas.comp ((hp.comp measurable_snd).prodMk
    ((measurable_of_countable (fun i : Fin n => gridTime T n i)).comp
      (measurable_fst.comp measurable_fst)))

private lemma pull_sq {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} {μ : Measure Path}
    {p : Ω → Path} (hp : Measurable p) (hm : γ.map p = μ)
    {f : Path → ℝ} (hf : Measurable f) (hlp : MemLp f 2 μ) :
    MemLp (fun z => f (p z)) 2 γ ∧ (∫ z, (f (p z))^2 ∂γ) = ∫ x, (f x)^2 ∂μ := by
  rw [← hm] at hlp ⊢
  exact ⟨(memLp_map_measure_iff hf.aestronglyMeasurable hp.aemeasurable).1 hlp,
    (integral_map hp.aemeasurable (hf.pow_const 2).aestronglyMeasurable).symm⟩

private lemma integral_cell_linear (T C : ℝ) (n k : ℕ) :
    (∫ t in gridTime T n k..gridTime T n (k+1), C * (t - gridTime T n k)) = C*(T/n)^2/2 := by
  have ht : IntervalIntegrable (fun t : ℝ => t) volume (gridTime T n k) (gridTime T n (k+1)) :=
    continuous_id.intervalIntegrable _ _
  have ha : IntervalIntegrable (fun _ : ℝ => gridTime T n k) volume
      (gridTime T n k) (gridTime T n (k+1)) := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ht ha,
    integral_id, intervalIntegral.integral_const, smul_eq_mul, ← gridTime_step T n k]
  ring

private lemma tagged_error {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [SFinite γ]
    {μ : Measure Path} {p : Ω → Path} (hp : Measurable p) (hm : γ.map p = μ)
    {T C : ℝ} {n : ℕ} (hT : 0 ≤ T) (hn : 0 < n) (hμ : IncrementBound T C μ) :
    MemLp (timeValue p - nodeValue T (n := n) p) 2 (taggedMeasure T n γ) ∧
    (∫ z : Tagged n Ω, (timeValue p z - nodeValue T p z)^2 ∂taggedMeasure T n γ) ≤
      C*T^2/(2*(n : ℝ)) := by
  let F := timeValue (n := n) p - nodeValue T p
  have hF : Measurable F := (timeValue_meas hp).sub (nodeValue_meas hp)
  have hi : ∀ i, ∀ t ∈ Cell T n i,
      Integrable (fun z => F ((i,t),z)^2) γ ∧
        (∫ z, F ((i,t),z)^2 ∂γ) ≤ C * (t - gridTime T n i) := by
    intro i t ht
    have ht' := Ioc_subset_Icc_self (grid_cell_subset hT hn i ht)
    obtain ⟨h₁, h₂⟩ := hμ.2 t ht' (gridTime T n i) (grid_node_mem hT hn i.isLt.le)
    have hmeas := (eval_meas t).sub (eval_meas (gridTime T n i))
    obtain ⟨hlp, he⟩ := pull_sq hp hm hmeas (memLp_square hmeas h₁)
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at h₂
    exact ⟨hlp.integrable_sq, he.le.trans h₂⟩
  have hc : ∀ i, Integrable (fun z => F (tag i z)^2) (cellMeasure T n γ i) := by
    intro i
    have hU : Continuous (fun t : ℝ => C * (t - gridTime T n i)) := by fun_prop
    exact cell_integrable hF i hU.integrableOn_Ioc (hi i)
  obtain ⟨hLp, hsum⟩ := tagged_energy hT hF hc
  refine ⟨hLp, ?_⟩
  change (∫ z, F z^2 ∂taggedMeasure T n γ) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ i : Fin n, C*(T/n)^2/2 := by
      apply Finset.sum_le_sum
      intro i _
      have hle := gridTime_mono hT n (Nat.le_succ (i : ℕ))
      have hU : Continuous (fun t : ℝ => C * (t - gridTime T n i)) := by fun_prop
      rw [← integral_cell_linear T C n i, intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_of_le hle]
      apply integral_mono_ae (hc i).integral_prod_left hU.integrableOn_Ioc
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact (hi i t ht).2
    _ = C*T^2/(2*(n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

private lemma bounded_second_moment {T C : ℝ} {μ : Measure Path}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hμ : IncrementBound T C μ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, MemLp (fun f : Path => f t) 2 μ ∧
      (∫ f : Path, (f t)^2 ∂μ) ≤ K := by
  refine ⟨2*((∫ f : Path, (f 0)^2 ∂μ) + C*T), ?_⟩
  intro t ht
  let u : Path → ℝ := fun f => f 0
  let v : Path → ℝ := fun f => f 0 - f t
  have hu : MemLp u 2 μ := memLp_square (eval_meas 0) hμ.1
  obtain ⟨hi, hB⟩ := hμ.2 0 ⟨le_rfl, hT⟩ t ht
  have hv : MemLp v 2 μ := memLp_square ((eval_meas 0).sub (eval_meas t)) hi
  have he (f : Path) : u f - v f = f t := by dsimp [u, v]; ring
  have huv : u - v = fun f : Path => f t := funext he
  refine ⟨huv ▸ hu.sub hv, ?_⟩
  have hb := sq_sub_moment hu hv
  simp only [he] at hb
  change (∫ f : Path, (f t)^2 ∂μ) ≤ 2 * ((∫ f : Path, (f 0)^2 ∂μ) +
    ∫ f : Path, (f 0 - f t)^2 ∂μ) at hb
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at hB
  linarith [mul_le_mul_of_nonneg_left ht.2 hC]

private lemma coupled_second_moment {T C D : ℝ} {μ ν : Measure Path}
    {γ : Measure (Path × Path)} (hγ : Coupling μ ν γ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, MemLp (fun z : Path × Path => z.1 t - z.2 t) 2 γ ∧
      (∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ≤ K := by
  obtain ⟨k, hk⟩ := bounded_second_moment hT hC hμ
  obtain ⟨l, hl⟩ := bounded_second_moment hT hD hν
  refine ⟨2 * (k+l), ?_⟩
  intro t ht
  obtain ⟨hf, hfe⟩ := pull_sq measurable_fst hγ.2.1 (eval_meas t) (hk t ht).1
  obtain ⟨hg, hge⟩ := pull_sq measurable_snd hγ.2.2 (eval_meas t) (hl t ht).1
  refine ⟨hf.sub hg, ?_⟩
  have h := sq_sub_moment hf hg
  rw [hfe, hge] at h
  linarith [(hk t ht).2, (hl t ht).2]

private lemma tagged_path_data {T : ℝ} {n : ℕ} (hT : 0 ≤ T) (hn : 0 < n)
    {γ : Measure (Path × Path)} [SFinite γ] {K : ℝ}
    (hs : ∀ t ∈ Icc 0 T, MemLp (fun z : Path × Path => z.1 t - z.2 t) 2 γ ∧
      (∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ) ≤ K) :
    Integrable (pathCost T) γ ∧
    MemLp (timeValue (n := n) Prod.fst - timeValue Prod.snd) 2 (taggedMeasure T n γ) ∧
    (∫ z : Tagged n (Path × Path),
      (timeValue Prod.fst z - timeValue Prod.snd z)^2 ∂taggedMeasure T n γ) =
      ∫ z, pathCost T z ∂γ := by
  let F := timeValue (n := n) (@Prod.fst Path Path) - timeValue Prod.snd
  let J : ℝ → ℝ := fun t => ∫ z : Path × Path, (z.1 t - z.2 t)^2 ∂γ
  have hF : Measurable F := (timeValue_meas measurable_fst).sub (timeValue_meas measurable_snd)
  have hslice : ∀ t ∈ Ioc 0 T,
      Integrable (fun z : Path × Path => (z.1 t - z.2 t)^2) γ ∧ J t ≤ K := by
    intro t ht
    exact ⟨(hs t (Ioc_subset_Icc_self ht)).1.integrable_sq, (hs t (Ioc_subset_Icc_self ht)).2⟩
  obtain ⟨hg, hswap, hi⟩ := path_fubini hT γ
    (continuous_const (y := K)).integrableOn_Ioc hslice
  have hcell (i : Fin n) : Integrable (fun z => F (tag i z)^2) (cellMeasure T n γ i) :=
    cell_integrable hF i (continuous_const (y := K)).integrableOn_Ioc
      (fun t ht => hslice t (grid_cell_subset hT hn i ht))
  obtain ⟨hLp, he⟩ := tagged_energy hT hF hcell
  refine ⟨hg, hLp, ?_⟩
  change (∫ z, F z^2 ∂taggedMeasure T n γ) = _
  rw [he, hswap]
  change (∑ i : Fin n, ∫ t in gridTime T n i..gridTime T n (i+1 : ℕ), J t) =
    ∫ t in Ioc 0 T, J t
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ∫ t in gridTime T n k..gridTime T n (k+1), J t) n]
  have hadj : ∀ k < n, IntervalIntegrable J volume (gridTime T n k) (gridTime T n (k+1)) := by
    intro k hk
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (gridTime_mono hT n (Nat.le_succ k))).2
      (hi.mono_set (grid_cell_subset hT hn ⟨k,hk⟩))
  rw [intervalIntegral.sum_integral_adjacent_intervals hadj, gridTime_zero,
    gridTime_end T hn, intervalIntegral.integral_of_le hT]

private lemma tagged_grid_data {T : ℝ} {n : ℕ} (hT : 0 ≤ T) (hn : 0 < n)
    {γ : Measure (Path × Path)} [SFinite γ]
    (hs : ∀ t ∈ Icc 0 T, MemLp (fun z : Path × Path => z.1 t - z.2 t) 2 γ) :
    Integrable (gridCost T n) (γ.map (Prod.map (gridEval T n) (gridEval T n))) ∧
    MemLp (nodeValue T (n := n) Prod.fst - nodeValue T Prod.snd) 2 (taggedMeasure T n γ) ∧
    (∫ z : Tagged n (Path × Path),
      (nodeValue T Prod.fst z - nodeValue T Prod.snd z)^2 ∂taggedMeasure T n γ) =
      ∫ q, gridCost T n q ∂γ.map (Prod.map (gridEval T n) (gridEval T n)) := by
  let F := nodeValue T (n := n) (@Prod.fst Path Path) - nodeValue T Prod.snd
  let S : Fin n → Path × Path → ℝ :=
    fun i z => (z.1 (gridTime T n i) - z.2 (gridTime T n i))^2
  let G := Prod.map (gridEval T n) (gridEval T n)
  have hG : Measurable G := (gridEval_meas T n).prodMap (gridEval_meas T n)
  have hF : Measurable F := (nodeValue_meas measurable_fst).sub (nodeValue_meas measurable_snd)
  have hS (i : Fin n) : Integrable (S i) γ :=
    (hs (gridTime T n i) (grid_node_mem hT hn i.isLt.le)).integrable_sq
  have hcost : Integrable (gridCost T n) (γ.map G) := by
    apply (integrable_map_measure (gridCost_meas T n).aestronglyMeasurable hG.aemeasurable).2
    exact (integrable_finsetSum Finset.univ (fun i _ => hS i)).const_mul (T/n)
  have hcell (i : Fin n) : Integrable (fun z => F (tag i z)^2) (cellMeasure T n γ i) :=
    cell_integrable hF i (continuous_const (y := ∫ z, S i z ∂γ)).integrableOn_Ioc
      (fun _ _ => ⟨hS i, le_rfl⟩)
  obtain ⟨hLp, he⟩ := tagged_energy hT hF hcell
  refine ⟨hcost, hLp, ?_⟩
  change (∫ z, F z^2 ∂taggedMeasure T n γ) = _
  rw [he]
  change (∑ i : Fin n, ∫ _ in gridTime T n i..gridTime T n (i+1 : ℕ), ∫ z, S i z ∂γ) =
    ∫ q, gridCost T n q ∂γ.map G
  simp only [intervalIntegral.integral_const, smul_eq_mul, gridTime_step]
  rw [integral_map hG.aemeasurable (gridCost_meas T n).aestronglyMeasurable]
  change (∑ i : Fin n, T/n * ∫ z, S i z ∂γ) = ∫ z, T/n * ∑ i : Fin n, S i z ∂γ
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hS i), Finset.mul_sum]

private lemma coupling_grid_error {T C D : ℝ} {n : ℕ} {μ ν : Measure Path}
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν)
    {γ : Measure (Path × Path)} (hγ : Coupling μ ν γ) :
    Integrable (pathCost T) γ ∧
    Integrable (gridCost T n) (γ.map (Prod.map (gridEval T n) (gridEval T n))) ∧
    |Real.sqrt (∫ z, pathCost T z ∂γ) -
      Real.sqrt (∫ q, gridCost T n q ∂γ.map (Prod.map (gridEval T n) (gridEval T n)))| ≤
      (Real.sqrt C + Real.sqrt D)*T/Real.sqrt (2*(n : ℝ)) := by
  let _ := hγ.1
  obtain ⟨K, hK⟩ := coupled_second_moment hγ hT.le hC hD hμ hν
  obtain ⟨hp, hpLp, hpE⟩ := tagged_path_data hT.le hn hK
  obtain ⟨hg, hgLp, hgE⟩ := tagged_grid_data hT.le hn (fun t ht => (hK t ht).1)
  obtain ⟨hXLp, hXE⟩ := tagged_error measurable_fst hγ.2.1 hT.le hn hμ
  obtain ⟨hYLp, hYE⟩ := tagged_error measurable_snd hγ.2.2 hT.le hn hν
  let M := taggedMeasure T n γ
  let A := timeValue (n := n) (@Prod.fst Path Path) - timeValue Prod.snd
  let B := nodeValue T (n := n) (@Prod.fst Path Path) - nodeValue T Prod.snd
  let X := timeValue (n := n) (@Prod.fst Path Path) - nodeValue T Prod.fst
  let Y := timeValue (n := n) (@Prod.snd Path Path) - nodeValue T Prod.snd
  have he (z : Tagged n (Path × Path)) : A z - B z = X z - Y z := by
    simp only [A, B, X, Y, Pi.sub_apply]
    ring
  have hroot (L : ℝ) (hL : 0 ≤ L) :
      Real.sqrt (L*T^2/(2*(n : ℝ))) = Real.sqrt L*T/Real.sqrt (2*(n : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg hL (sq_nonneg T)), Real.sqrt_mul hL, Real.sqrt_sq hT.le]
  refine ⟨hp, hg, ?_⟩
  rw [← hpE, ← hgE]
  calc
    _ ≤ Real.sqrt (∫ z, (A z - B z)^2 ∂M) := sqrt_sq_sub_bound hpLp hgLp
    _ = Real.sqrt (∫ z, (X z - Y z)^2 ∂M) := by simp_rw [he]
    _ ≤ Real.sqrt (∫ z, (X z)^2 ∂M) + Real.sqrt (∫ z, (Y z)^2 ∂M) :=
      sqrt_sq_sub_le_add hXLp hYLp
    _ ≤ Real.sqrt (C*T^2/(2*(n : ℝ))) + Real.sqrt (D*T^2/(2*(n : ℝ))) :=
      add_le_add (Real.sqrt_le_sqrt hXE) (Real.sqrt_le_sqrt hYE)
    _ = (Real.sqrt C + Real.sqrt D)*T/Real.sqrt (2*(n : ℝ)) := by
      rw [hroot C hC, hroot D hD]
      ring

private lemma grid_estimate {T C D : ℝ} {μ ν : Measure Path}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) {n : ℕ} (hn : 0 < n) :
    |transport μ ν (pathCost T) -
      transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
      (Real.sqrt C + Real.sqrt D)*T/Real.sqrt (2*(n : ℝ)) := by
  let E := gridEval T n
  have hE := gridEval_meas T n
  let P := transport μ ν (pathCost T)
  let Q := transport (μ.map E) (ν.map E) (gridCost T n)
  let ε := (Real.sqrt C + Real.sqrt D)*T/Real.sqrt (2*(n : ℝ))
  change |P - Q| ≤ ε
  let γ₀ := μ.prod ν
  have hγ₀ : Coupling μ ν γ₀ := prod_coupling μ ν
  obtain ⟨hpi₀, hgi₀, _⟩ := coupling_grid_error hT hC hD hn hμ hν hγ₀
  have ht₁ : Q - ε ≤ P := by
    apply le_transport (pathCost_nonneg hT.le) hγ₀ hpi₀
    intro γ hγ _
    obtain ⟨_, hg, hb⟩ := coupling_grid_error hT hC hD hn hμ hν hγ
    have hq : Q ≤ Real.sqrt (∫ z, gridCost T n z ∂γ.map (Prod.map E E)) :=
      transport_le (gridCost_nonneg hT.le n) (map_coupling hγ hE) hg
    have hlow := (abs_le.mp hb).1
    change -ε ≤ _ at hlow
    linarith
  have ht₂ : P - ε ≤ Q := by
    apply le_transport (gridCost_nonneg hT.le n) (map_coupling hγ₀ hE) hgi₀
    intro ρ hρ _
    obtain ⟨γ, hγ, hmap⟩ := lift_coupling hE hρ
    obtain ⟨hp, _, hb⟩ := coupling_grid_error hT hC hD hn hμ hν hγ
    have hp' : P ≤ Real.sqrt (∫ z, pathCost T z ∂γ) :=
      transport_le (pathCost_nonneg hT.le) hγ hp
    have hhigh := (abs_le.mp hb).2
    change _ - Real.sqrt (∫ q, gridCost T n q ∂γ.map (Prod.map E E)) ≤ ε at hhigh
    rw [hmap] at hhigh
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end MO98887

open OMA.S_mo_98887

theorem OMA.solution : type_of% @OMA.S_mo_98887.main := by
  constructor
  · intro T C D μ ν _ _ hT hC hD hμ hν n hn
    exact MO98887.grid_estimate hT hC hD hμ hν hn
  · intro T W _ hT hW x y b c σ τ hσ hτ
    exact MO98887.constant_formula hT hW x y b c σ τ hσ hτ
