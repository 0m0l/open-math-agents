import OMAStatements.S_mo_397004
import Mathlib

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace OMA_mo_397004

private lemma tendsto_add_right_nhdsNE (t : ℝ) :
    Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝[≠] t) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0))
    simpa only [add_zero] using h0
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_Ioi] at hr
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith

private lemma tendsto_sub_right_nhdsNE (t : ℝ) :
    Tendsto (fun r : ℝ => t - r) (𝓝[>] 0) (𝓝[≠] t) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun r : ℝ => t - r) (𝓝[>] 0) (𝓝 (t - 0)) :=
      tendsto_const_nhds.sub (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0))
    simpa only [sub_zero] using h0
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mem_Ioi] at hr
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith

/-- Pointwise limit of globally convex functions is globally convex. -/
private lemma convexOn_of_tendsto_pointwise {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {fSeq : ℕ → E → ℝ} {f : E → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fSeq i))
    (hlim : ∀ x, Tendsto (fun i => fSeq i x) atTop (𝓝 (f x))) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h1 : Tendsto (fun i => fSeq i (a • x + b • y)) atTop (𝓝 (f (a • x + b • y))) :=
    hlim (a • x + b • y)
  have h2 : Tendsto (fun i => a * fSeq i x + b * fSeq i y) atTop (𝓝 (a * f x + b * f y)) :=
    ((hlim x).const_mul a).add ((hlim y).const_mul b)
  exact le_of_tendsto_of_tendsto' h1 h2 fun i => (hconv i).2 (mem_univ x) (mem_univ y) ha hb hab

/-- A globally convex function uniformly bounded by `M` on `closedBall 0 (R + 1)` is
`(2 * M)`-Lipschitz on `closedBall 0 R`. -/
private lemma convexOn_lipschitzOn_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {R M : ℝ} (hconv : ConvexOn ℝ Set.univ h)
    (hM : 0 ≤ M) (hbdd : ∀ z ∈ Metric.closedBall (0 : E) (R + 1), |h z| ≤ M) :
    LipschitzOnWith (Real.toNNReal (2 * M)) h (Metric.closedBall (0 : E) R) := by
  have hhalf : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      h y - h x ≤ 2 * M * dist y x := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp
    · set d : ℝ := ‖y - x‖
      have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
      set z : E := y + d⁻¹ • (y - x)
      have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hz : z ∈ Metric.closedBall (0 : E) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖y + d⁻¹ • (y - x)‖ ≤ ‖y‖ + ‖d⁻¹ • (y - x)‖ := norm_add_le _ _
          _ = ‖y‖ + d⁻¹ * d := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
          _ = ‖y‖ + 1 := by rw [inv_mul_cancel₀ hd.ne']
          _ ≤ R + 1 := by linarith
      have hy_mem_big : y ∈ Metric.closedBall (0 : E) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have h1d : 0 < 1 + d := by linarith
      have hcomb : (1 + d)⁻¹ • x + (d / (1 + d)) • z = y := by
        have hne : 1 + d ≠ 0 := h1d.ne'
        have hdne : d ≠ 0 := hd.ne'
        simp only [z, smul_add, smul_smul, smul_sub]
        have hcoef1 : d / (1 + d) * d⁻¹ = (1 + d)⁻¹ := by
          field_simp [hne, hdne]
        rw [hcoef1]
        have hcoef2 : d / (1 + d) + (1 + d)⁻¹ = 1 := by
          field_simp [hne]
          ring
        calc
          (1 + d)⁻¹ • x + ((d / (1 + d)) • y + ((1 + d)⁻¹ • y - (1 + d)⁻¹ • x))
              = (d / (1 + d) + (1 + d)⁻¹) • y := by module
          _ = (1 : ℝ) • y := by rw [hcoef2]
          _ = y := one_smul ℝ y
      have hsum1 : (1 + d)⁻¹ + d / (1 + d) = 1 := by
        field_simp [h1d.ne']
      have hcvx := hconv.2 (mem_univ x) (mem_univ z)
        (inv_nonneg.mpr h1d.le) (div_nonneg hd.le h1d.le) hsum1
      rw [hcomb] at hcvx
      simp only [smul_eq_mul] at hcvx
      have hmul : (1 + d) * h y ≤ h x + d * h z := by
        have h1 := mul_le_mul_of_nonneg_left hcvx h1d.le
        have hne : 1 + d ≠ 0 := h1d.ne'
        have hrhs : (1 + d) * ((1 + d)⁻¹ * h x + d / (1 + d) * h z) = h x + d * h z := by
          field_simp [hne]
        linarith
      have hzy : h z - h y ≤ 2 * M := by
        have hz' := abs_le.mp (hbdd z hz)
        have hy' := abs_le.mp (hbdd y hy_mem_big)
        linarith
      calc
        h y - h x ≤ d * (h z - h y) := by linarith
        _ ≤ d * (2 * M) := mul_le_mul_of_nonneg_left hzy hd.le
        _ = 2 * M * dist y x := by rw [dist_eq_norm, mul_comm]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, abs_le]
  constructor
  · have := hhalf x hx y hy
    rw [dist_comm] at this
    linarith
  · have := hhalf y hy x hx
    linarith

/-- On a closed interval `[a, b]` with `a < b`, a smooth curve `γ` into `ℝⁿ` is Lipschitz and
satisfies a quadratic chord-deviation bound controlled by `sup_{[a, b]} ‖γ''‖`. -/
private lemma contDiffOn_lipschitz_and_chord {n : ℕ} {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) :
    ∃ (Lγ : ℝ≥0) (C : ℝ), 0 ≤ C ∧ LipschitzOnWith Lγ γ (Icc a b) ∧
      ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
        ‖γ (u * t₁ + v * t₂) - (u • γ t₁ + v • γ t₂)‖ ≤
          (C / 2) * (u * t₁ ^ 2 + v * t₂ ^ 2 - (u * t₁ + v * t₂) ^ 2) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hγ1 : ContDiffOn ℝ 1 γ (Icc a b) := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hγ2 : ContDiffOn ℝ 2 γ (Icc a b) := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont1 : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) := by
    have := hγ1.continuousOn_iteratedDerivWithin (m := 1) (by simp) hud
    simpa [iteratedDerivWithin_one] using this
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 γ (Icc a b)) (Icc a b) :=
    hγ2.continuousOn_iteratedDerivWithin (m := 2) (by simp) hud
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  set Lγ : ℝ≥0 := Real.toNNReal (max K 0)
  set C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hLip : LipschitzOnWith Lγ γ (Icc a b) := by
    apply Convex.lipschitzOnWith_of_nnnorm_derivWithin_le (convex_Icc a b)
    · exact hγ1.differentiableOn (by simp)
    · intro x hx
      have h1 : ‖derivWithin γ (Icc a b) x‖ ≤ max K 0 := (hK x hx).trans (le_max_left _ _)
      exact_mod_cast (by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]
        exact h1 : (‖derivWithin γ (Icc a b) x‖₊ : ℝ) ≤ (Lγ : ℝ))
  refine ⟨Lγ, C, hC, hLip, ?_⟩
  have hγ_open : ContDiffOn ℝ 2 γ (Ioo a b) := hγ2.mono Ioo_subset_Icc_self
  have hφ_cvx : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ≤ 1 →
      ConvexOn ℝ (Icc a b) (fun t => @inner ℝ _ _ w (γ t) + (C / 2) * t ^ 2) := by
    intro w hw
    let f₁ : ℝ → ℝ := fun t => @inner ℝ _ _ w (γ t)
    let f₂ : ℝ → ℝ := fun t => (C / 2) * t ^ 2
    let φ : ℝ → ℝ := fun t => f₁ t + f₂ t
    have hcont_φ : ContinuousOn φ (Icc a b) :=
      ((continuous_const.inner continuous_id).comp_continuousOn hγ.continuousOn).add
        (continuousOn_const.mul (continuousOn_pow 2))
    have hdiff_f₁_open : DifferentiableOn ℝ f₁ (Ioo a b) := by
      intro t ht
      have hdt := (hγ_open.differentiableOn (by simp) t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
      exact ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt).differentiableAt.differentiableWithinAt
    have hderiv_φ_eq : EqOn (deriv φ) (fun t => @inner ℝ _ _ w (deriv γ t) + C * t) (Ioo a b) := by
      intro t ht
      have hdt := (hγ_open.differentiableOn (by simp) t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
      have hf1 : HasDerivAt f₁ (@inner ℝ _ _ w (deriv γ t)) t :=
        (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
      have hf2 : HasDerivAt f₂ (C * t) t := by
        have h1 : HasDerivAt (fun s : ℝ => (C / 2) * s ^ 2) ((C / 2) * (2 * t ^ 1)) t :=
          (hasDerivAt_pow 2 t).const_mul (C / 2)
        convert h1 using 1
        ring
      exact (hf1.add hf2).deriv
    have hdiff_derivγ : DifferentiableOn ℝ (deriv γ) (Ioo a b) := by
      have h1 : ContDiffOn ℝ 1 (derivWithin γ (Ioo a b)) (Ioo a b) :=
        hγ_open.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
      have hEq : EqOn (deriv γ) (derivWithin γ (Ioo a b)) (Ioo a b) := fun t ht =>
        (derivWithin_of_isOpen isOpen_Ioo ht).symm
      exact (h1.differentiableOn (by simp)).congr hEq
    have hdiff_φ : DifferentiableOn ℝ φ (interior (Icc a b)) := by
      rw [interior_Icc]
      exact hdiff_f₁_open.add ((differentiable_pow 2).const_mul (C / 2)).differentiableOn
    have hdiff_φ' : DifferentiableOn ℝ (deriv φ) (interior (Icc a b)) := by
      rw [interior_Icc]
      have h1 : DifferentiableOn ℝ (fun t => @inner ℝ _ _ w (deriv γ t) + C * t) (Ioo a b) := by
        refine DifferentiableOn.add ?_ ((differentiable_id.const_mul C).differentiableOn)
        intro t ht
        have hdt := (hdiff_derivγ t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
        exact ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt).differentiableAt.differentiableWithinAt
      exact h1.congr hderiv_φ_eq
    apply convexOn_of_deriv2_nonneg (convex_Icc a b) hcont_φ hdiff_φ hdiff_φ'
    intro t ht
    rw [interior_Icc] at ht
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have hderiv2_eq : deriv (deriv φ) t =
        deriv (fun s => @inner ℝ _ _ w (deriv γ s) + C * s) t :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hderiv_φ_eq)
    rw [hderiv2_eq]
    have hdt := (hdiff_derivγ t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have h1 : HasDerivAt (fun s => @inner ℝ _ _ w (deriv γ s))
        (@inner ℝ _ _ w (deriv (deriv γ) t)) t :=
      (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => C * s) C t := by
      simpa using (hasDerivAt_id t).const_mul C
    have h12 : HasDerivAt (fun s => @inner ℝ _ _ w (deriv γ s) + C * s)
        (@inner ℝ _ _ w (deriv (deriv γ) t) + C) t := h1.add h2
    rw [h12.deriv]
    have hdd_eq : deriv (deriv γ) t = iteratedDerivWithin 2 γ (Icc a b) t := by
      have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hEq1 : deriv γ =ᶠ[𝓝 t] derivWithin γ (Icc a b) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs =>
          (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
      rw [hEq1.deriv_eq, ← derivWithin_of_mem_nhds hmem]
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [hdd_eq]
    have hcs : |@inner ℝ _ _ w (iteratedDerivWithin 2 γ (Icc a b) t)| ≤ C := by
      calc
        |@inner ℝ _ _ w (iteratedDerivWithin 2 γ (Icc a b) t)|
            ≤ ‖w‖ * ‖iteratedDerivWithin 2 γ (Icc a b) t‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * C := mul_le_mul hw ((hC₀ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
            (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    linarith [(abs_le.mp hcs).1]
  intro t₁ ht₁ t₂ ht₂ u v hu hv huv
  set d : EuclideanSpace ℝ (Fin n) := γ (u * t₁ + v * t₂) - (u • γ t₁ + v • γ t₂)
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    have hsq : u * t₁ ^ 2 + v * t₂ ^ 2 - (u * t₁ + v * t₂) ^ 2 = u * v * (t₁ - t₂) ^ 2 := by
      have h1 : u = 1 - v := by linarith
      rw [h1]
      ring
    rw [hsq]
    positivity
  · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    set w : EuclideanSpace ℝ (Fin n) := (‖d‖⁻¹ : ℝ) • d
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos), inv_mul_cancel₀ hdpos.ne']
    have hcvx := (hφ_cvx w hw).2 ht₁ ht₂ hu hv huv
    have hinner_d : @inner ℝ _ _ w d = ‖d‖ := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      field_simp [hdpos.ne']
    have hinner_expand : @inner ℝ _ _ w d =
        @inner ℝ _ _ w (γ (u * t₁ + v * t₂)) -
          (u * @inner ℝ _ _ w (γ t₁) + v * @inner ℝ _ _ w (γ t₂)) := by
      simp only [d, inner_sub_right, inner_add_right, inner_smul_right]
    simp only [smul_eq_mul] at hcvx
    linarith

/-- Composing a globally convex Lipschitz function with a `C^2` curve yields a semiconvex function
on `[a, b]`. -/
private lemma semiconvex_comp {n : ℕ} {a b R C : ℝ} {L : ℝ≥0}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ_ball : ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hchord : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ‖γ (u * t₁ + v * t₂) - (u • γ t₁ + v • γ t₂)‖ ≤
        (C / 2) * (u * t₁ ^ 2 + v * t₂ ^ 2 - (u * t₁ + v * t₂) ^ 2))
    (hconv : ConvexOn ℝ Set.univ h)
    (hLip : LipschitzOnWith L h (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :
    ConvexOn ℝ (Icc a b) (fun t => h (γ t) + ((L : ℝ) * C / 2) * t ^ 2) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro t₁ ht₁ t₂ ht₂ u v hu hv huv
  have ht : u * t₁ + v * t₂ ∈ Icc a b := convex_Icc a b ht₁ ht₂ hu hv huv
  have hmid_ball : u • γ t₁ + v • γ t₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R (hγ_ball t₁ ht₁) (hγ_ball t₂ ht₂) hu hv huv
  have h1 : h (γ (u * t₁ + v * t₂)) - h (u • γ t₁ + v • γ t₂) ≤
      (L : ℝ) * ‖γ (u * t₁ + v * t₂) - (u • γ t₁ + v • γ t₂)‖ := by
    have hdist := hLip.dist_le_mul (γ (u * t₁ + v * t₂)) (hγ_ball _ ht) _ hmid_ball
    rw [Real.dist_eq, dist_eq_norm] at hdist
    exact (le_abs_self _).trans hdist
  have h2 : h (u • γ t₁ + v • γ t₂) ≤ u * h (γ t₁) + v * h (γ t₂) := by
    simpa [smul_eq_mul] using hconv.2 (mem_univ (γ t₁)) (mem_univ (γ t₂)) hu hv huv
  have h3 : (L : ℝ) * ‖γ (u * t₁ + v * t₂) - (u • γ t₁ + v • γ t₂)‖ ≤
      ((L : ℝ) * C / 2) * (u * t₁ ^ 2 + v * t₂ ^ 2 - (u * t₁ + v * t₂) ^ 2) := by
    have := mul_le_mul_of_nonneg_left (hchord t₁ ht₁ t₂ ht₂ u v hu hv huv) L.coe_nonneg
    linarith
  simp only [smul_eq_mul]
  linarith

/-- For a convex function `g` on `[a, b]` differentiable at `t ∈ (a, b)`, its derivative is
sandwiched between the left and right secant slopes on `[a, b]`. -/
private lemma convexOn_slope_le_deriv_le_slope {a b t h : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc a b) g) (ht : t ∈ Ioo a b) (hh : 0 < h)
    (htl : t - h ∈ Icc a b) (htr : t + h ∈ Icc a b) (hdiff : DifferentiableAt ℝ g t) :
    (g t - g (t - h)) / h ≤ deriv g t ∧ deriv g t ≤ (g (t + h) - g t) / h := by
  have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  constructor
  · have hlim : Tendsto (fun r : ℝ => slope g t (t - r)) (𝓝[>] 0) (𝓝 (deriv g t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp (tendsto_sub_right_nhdsNE t)
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (g t - g (t - h)) / h ≤ slope g t (t - r) := by
      have hIoo : Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hh
      filter_upwards [hIoo] with r hr
      have htr' : t - r ∈ Icc a b := ⟨by linarith [htl.1, hr.2], by linarith [htIcc.2, hr.1]⟩
      have hmono := hconv.secant_mono htIcc htl htr' (by linarith) (by linarith [hr.1])
        (by linarith [hr.2])
      have h_lhs : (g (t - h) - g t) / ((t - h) - t) = (g t - g (t - h)) / h := by
        have hne : h ≠ 0 := hh.ne'
        field_simp [hne]
        ring
      have h_rhs : (g (t - r) - g t) / ((t - r) - t) = slope g t (t - r) := by
        simp [slope_def_field]
      linarith
    exact ge_of_tendsto hlim hev
  · have hlim : Tendsto (fun r : ℝ => slope g t (t + r)) (𝓝[>] 0) (𝓝 (deriv g t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp (tendsto_add_right_nhdsNE t)
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, slope g t (t + r) ≤ (g (t + h) - g t) / h := by
      have hIoo : Ioo (0 : ℝ) h ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hh
      filter_upwards [hIoo] with r hr
      have htr' : t + r ∈ Icc a b := ⟨by linarith [htIcc.1, hr.1], by linarith [htr.2, hr.2]⟩
      have hmono := hconv.secant_mono htIcc htr' htr (by linarith [hr.1]) (by linarith)
        (by linarith [hr.2])
      have h_lhs : (g (t + r) - g t) / ((t + r) - t) = slope g t (t + r) := by
        simp [slope_def_field]
      have h_rhs : (g (t + h) - g t) / ((t + h) - t) = (g (t + h) - g t) / h := by
        simp [add_sub_cancel_left]
      linarith
    exact le_of_tendsto hlim hev

/-- If a sequence of convex BV functions on `[a, b]` converges pointwise to a BV function `g`,
then their derivatives converge to `deriv g` almost everywhere on `(a, b)`. -/
private lemma convexOn_deriv_tendsto_ae {a b : ℝ} (hab : a < b)
    {gSeq : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hconvSeq : ∀ᶠ i in atTop, ConvexOn ℝ (Icc a b) (gSeq i))
    (hbvSeq : ∀ᶠ i in atTop, BoundedVariationOn (gSeq i) (Icc a b))
    (hbv : BoundedVariationOn g (Icc a b))
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun i => gSeq i t) atTop (𝓝 (g t))) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b → Tendsto (fun i => deriv (gSeq i) t) atTop (𝓝 (deriv g t)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hconvSeq
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbvSeq
  set N := max N₁ N₂
  have hdiff_g : ∀ᵐ t ∂volume, t ∈ uIcc a b → DifferentiableAt ℝ g t :=
    (uIcc_of_le hab.le ▸ hbv).ae_differentiableAt_of_mem_uIcc
  have hdiff_seq : ∀ i : ℕ, ∀ᵐ t ∂volume, i ≥ N → t ∈ uIcc a b → DifferentiableAt ℝ (gSeq i) t := by
    intro i
    by_cases hi : i ≥ N
    · have hbvi : BoundedVariationOn (gSeq i) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact hN₂ i (le_trans (le_max_right _ _) hi)
      filter_upwards [hbvi.ae_differentiableAt_of_mem_uIcc] with t ht _ htmem
      exact ht htmem
    · exact Eventually.of_forall fun t h => absurd h hi
  have hdiff_all : ∀ᵐ t ∂volume, ∀ i : ℕ, i ≥ N → t ∈ uIcc a b → DifferentiableAt ℝ (gSeq i) t :=
    ae_all_iff.mpr hdiff_seq
  filter_upwards [hdiff_g, hdiff_all] with t htg htseq ht_Ioo
  have ht_uIcc : t ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact Ioo_subset_Icc_self ht_Ioo
  have hdg : DifferentiableAt ℝ g t := htg ht_uIcc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hdg.hasDerivAt) (ε / 2) (half_pos hε)
  set h : ℝ := min (δ / 2) (min ((t - a) / 2) ((b - t) / 2))
  have hh : 0 < h := by
    refine lt_min (half_pos hδ) (lt_min ?_ ?_)
    · linarith [ht_Ioo.1]
    · linarith [ht_Ioo.2]
  have hhδ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have htl : t - h ∈ Icc a b := by
    have h1 : h ≤ (t - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have htr : t + h ∈ Icc a b := by
    have h1 : h ≤ (b - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have hgl : deriv g t - ε / 2 < (g t - g (t - h)) / h := by
    have hs := hδ_spec (show t - h ≠ t by linarith) (by
      rw [Real.dist_eq, show t - h - t = -h by ring, abs_neg, abs_of_pos hh]
      exact hhδ)
    rw [Real.dist_eq, slope_def_field] at hs
    have heq : (g (t - h) - g t) / (t - h - t) = (g t - g (t - h)) / h := by
      have hne : h ≠ 0 := hh.ne'
      field_simp [hne]
      ring
    rw [heq] at hs
    linarith [(abs_lt.mp hs).1]
  have hgr : (g (t + h) - g t) / h < deriv g t + ε / 2 := by
    have hs := hδ_spec (show t + h ≠ t by linarith) (by
      rw [Real.dist_eq, show t + h - t = h by ring, abs_of_pos hh]
      exact hhδ)
    rw [Real.dist_eq, slope_def_field] at hs
    have heq : (g (t + h) - g t) / (t + h - t) = (g (t + h) - g t) / h := by
      simp [add_sub_cancel_left]
    rw [heq] at hs
    linarith [(abs_lt.mp hs).2]
  have hlim_l : Tendsto (fun i => (gSeq i t - gSeq i (t - h)) / h) atTop
      (𝓝 ((g t - g (t - h)) / h)) :=
    ((hlim t (Ioo_subset_Icc_self ht_Ioo)).sub (hlim (t - h) htl)).div_const h
  have hlim_r : Tendsto (fun i => (gSeq i (t + h) - gSeq i t) / h) atTop
      (𝓝 ((g (t + h) - g t) / h)) :=
    ((hlim (t + h) htr).sub (hlim t (Ioo_subset_Icc_self ht_Ioo))).div_const h
  have hev_l : ∀ᶠ i in atTop, deriv g t - ε < (gSeq i t - gSeq i (t - h)) / h :=
    hlim_l.eventually (Ioi_mem_nhds (by linarith))
  have hev_r : ∀ᶠ i in atTop, (gSeq i (t + h) - gSeq i t) / h < deriv g t + ε :=
    hlim_r.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_l.and hev_r)
  refine ⟨max N M, fun i hi => ?_⟩
  have hiN : N ≤ i := le_trans (le_max_left _ _) hi
  have hiM : M ≤ i := le_trans (le_max_right _ _) hi
  have hsand := convexOn_slope_le_deriv_le_slope
    (hN₁ i (le_trans (le_max_left _ _) hiN)) ht_Ioo hh htl htr (htseq i hiN ht_uIcc)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hM i hiM).1, hsand.1], by linarith [(hM i hiM).2, hsand.2]⟩

/-- For a Lipschitz curve `φ : ℝ → EuclideanSpace ℝ (Fin m)` on `[a, b]` (`a ≤ b`),
its derivative is interval-integrable and bounded a.e. by `K`, and its total variation
`eVariationOn φ (Icc a b)` equals `ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖)`. -/
private lemma lipschitzOn_eVariationOn_eq_integral_norm_deriv {m : ℕ} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) {φ : ℝ → EuclideanSpace ℝ (Fin m)} (hφ : LipschitzOnWith K φ (Icc a b)) :
    eVariationOn φ (Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖) ∧
    AEStronglyMeasurable (fun t => ‖deriv φ t‖) (volume.restrict (uIoc a b)) ∧
    (∀ᵐ t ∂volume, t ∈ uIoc a b → ‖deriv φ t‖ ≤ (K : ℝ)) := by
  have hφ_uIcc : LipschitzOnWith K φ (uIcc a b) := by rwa [uIcc_of_le hab]
  have hbv : BoundedVariationOn φ (Icc a b) := by
    have h1 : eVariationOn φ (Icc a b) ≤ (K : ENNReal) * eVariationOn id (Icc a b) :=
      hφ.comp_eVariationOn_le (f := φ) (g := id) (fun x hx => hx)
    rw [eVariationOn_id_Icc] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
  have hdiff_ae : ∀ᵐ t ∂volume, t ∈ uIcc a b → DifferentiableAt ℝ φ t :=
    (uIcc_of_le hab ▸ hbv).ae_differentiableAt_of_mem_uIcc
  -- Coordinatewise Lipschitz and AC
  have hcoord_lip : ∀ j : Fin m, LipschitzOnWith K (fun t => (φ t) j) (uIcc a b) := by
    intro j
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 : dist ((φ x) j) ((φ y) j) ≤ dist (φ x) (φ y) := by
      rw [Real.dist_eq, dist_eq_norm]
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (φ x - φ y) j
    exact h1.trans (hφ_uIcc.dist_le_mul x hx y hy)
  have hcoord_ac : ∀ j : Fin m, AbsolutelyContinuousOnInterval (fun t => (φ t) j) a b :=
    fun j => (hcoord_lip j).absolutelyContinuousOnInterval
  have hcoord_int : ∀ j : Fin m, IntervalIntegrable (fun t => deriv (fun s => (φ s) j) t) volume a b :=
    fun j => (hcoord_ac j).intervalIntegrable_deriv
  have hderiv_coord_ae : ∀ j : Fin m, ∀ᵐ t ∂volume, t ∈ uIcc a b →
      (deriv φ t) j = deriv (fun s => (φ s) j) t := by
    intro j
    filter_upwards [hdiff_ae] with t ht htmem
    have h1 := (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t (ht htmem).hasDerivAt
    simpa [Function.comp_def, PiLp.proj_apply] using h1.deriv.symm
  -- Norm bound a.e. on uIoc a b
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
  have hnorm_le_ae : ∀ᵐ t ∂volume, t ∈ uIoc a b → ‖deriv φ t‖ ≤ (K : ℝ) := by
    filter_upwards [hdiff_ae, hne_b] with t ht htb htmem
    rw [uIoc_of_le hab] at htmem
    have ht_Ioo : t ∈ Ioo a b := ⟨htmem.1, lt_of_le_of_ne htmem.2 htb⟩
    have hdt : HasDerivAt φ (deriv φ t) t :=
      (ht (uIcc_of_le hab ▸ Ioc_subset_Icc_self htmem)).hasDerivAt
    have hlim : Tendsto (fun r : ℝ => ‖slope φ t (t + r)‖) (𝓝[>] 0) (𝓝 ‖deriv φ t‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hdt).norm.comp (tendsto_add_right_nhdsNE t)
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖slope φ t (t + r)‖ ≤ (K : ℝ) := by
      have hIoo : Ioo (0 : ℝ) (b - t) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr ht_Ioo.2)
      filter_upwards [hIoo] with r hr
      have htr : t + r ∈ Icc a b := ⟨by linarith [ht_Ioo.1, hr.1], by linarith [hr.2]⟩
      have hd := hφ.dist_le_mul (t + r) htr t (Ioo_subset_Icc_self ht_Ioo)
      rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr.1] at hd
      rw [slope_def_module, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr.1)]
      exact (inv_mul_le_iff₀ hr.1).mpr (by linarith)
    exact le_of_tendsto hlim hev
  -- IntervalIntegrable and AEStronglyMeasurable of deriv φ via coordinatewise integrability
  have hderiv_int : IntervalIntegrable (deriv φ) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_eval_piLp fun j => ?_
    have hj : Integrable (fun t => deriv (fun s => (φ s) j) t) (volume.restrict (uIoc a b)) :=
      intervalIntegrable_iff.mp (hcoord_int j)
    refine hj.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hderiv_coord_ae j] with t ht htmem
    exact (ht (uIoc_subset_uIcc htmem)).symm
  have hnorm_meas : AEStronglyMeasurable (fun t => ‖deriv φ t‖) (volume.restrict (uIoc a b)) :=
    (intervalIntegrable_iff.mp hderiv_int).aestronglyMeasurable.norm
  -- FTC for φ on any [x, y] ⊆ [a, b]
  have hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      φ y - φ x = ∫ t in x..y, deriv φ t := by
    intro x hx y hy hxy
    have hsub : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hxy, uIcc_of_le hab]
      exact Icc_subset_Icc hx.1 hy.2
    have hint_xy : IntervalIntegrable (deriv φ) volume x y := hderiv_int.mono_set hsub
    ext j
    rw [PiLp.sub_apply]
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj j) hint_xy
    simp only [PiLp.proj_apply] at hproj
    rw [← hproj]
    have hcongr : ∫ t in x..y, (deriv φ t) j = ∫ t in x..y, deriv (fun s => (φ s) j) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hderiv_coord_ae j] with t ht htmem
      exact ht (hsub (uIoc_subset_uIcc htmem))
    rw [hcongr]
    exact ((hcoord_ac j).mono hsub).integral_deriv_eq_sub.symm
  -- Upper bound: eVariationOn φ (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖)
  have hle : eVariationOn φ (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖) := by
    rw [eVariationOn]
    refine iSup_le ?_
    rintro ⟨k, u, hu_mono, hu_mem⟩
    have hstep : ∀ i ∈ Finset.range k,
        edist (φ (u (i + 1))) (φ (u i)) ≤
          ENNReal.ofReal (∫ t in u i..u (i + 1), ‖deriv φ t‖) := by
      intro i _
      have hle_i : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      rw [edist_dist, dist_eq_norm, hftc (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1)) hle_i]
      exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hle_i)
    calc
      ∑ i ∈ Finset.range k, edist (φ (u (i + 1))) (φ (u i))
          ≤ ∑ i ∈ Finset.range k, ENNReal.ofReal (∫ t in u i..u (i + 1), ‖deriv φ t‖) :=
        Finset.sum_le_sum hstep
      _ = ENNReal.ofReal (∑ i ∈ Finset.range k, ∫ t in u i..u (i + 1), ‖deriv φ t‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact intervalIntegral.integral_nonneg (hu_mono (Nat.le_succ i)) fun _ _ => norm_nonneg _
      _ = ENNReal.ofReal (∫ t in u 0..u k, ‖deriv φ t‖) := by
        congr 1
        refine intervalIntegral.sum_integral_adjacent_intervals fun i _ => ?_
        have hsub : uIcc (u i) (u (i + 1)) ⊆ uIcc a b := by
          rw [uIcc_of_le (hu_mono (Nat.le_succ i)), uIcc_of_le hab]
          exact Icc_subset_Icc (hu_mem i).1 (hu_mem (i + 1)).2
        exact hderiv_int.norm.mono_set hsub
      _ ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖) := by
        apply ENNReal.ofReal_le_ofReal
        have hsub1 : uIcc a (u 0) ⊆ uIcc a b := by
          rw [uIcc_of_le (hu_mem 0).1, uIcc_of_le hab]
          exact Icc_subset_Icc le_rfl (hu_mem 0).2
        have hsub2 : uIcc (u 0) (u k) ⊆ uIcc a b := by
          rw [uIcc_of_le (hu_mono (Nat.zero_le k)), uIcc_of_le hab]
          exact Icc_subset_Icc (hu_mem 0).1 (hu_mem k).2
        have hsub3 : uIcc (u k) b ⊆ uIcc a b := by
          rw [uIcc_of_le (hu_mem k).2, uIcc_of_le hab]
          exact Icc_subset_Icc (hu_mem k).1 le_rfl
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hderiv_int.norm.mono_set hsub1) (hderiv_int.norm.mono_set hsub2)
        have hsub12 : uIcc a (u k) ⊆ uIcc a b := by
          rw [uIcc_of_le (hu_mem k).1, uIcc_of_le hab]
          exact Icc_subset_Icc le_rfl (hu_mem k).2
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hderiv_int.norm.mono_set hsub12) (hderiv_int.norm.mono_set hsub3)
        have hnn1 : 0 ≤ ∫ t in a..u 0, ‖deriv φ t‖ :=
          intervalIntegral.integral_nonneg (hu_mem 0).1 fun _ _ => norm_nonneg _
        have hnn3 : 0 ≤ ∫ t in u k..b, ‖deriv φ t‖ :=
          intervalIntegral.integral_nonneg (hu_mem k).2 fun _ _ => norm_nonneg _
        linarith
  -- Lower bound: ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖) ≤ eVariationOn φ (Icc a b)
  have hge : ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖) ≤ eVariationOn φ (Icc a b) := by
    let V : ℝ → ℝ := fun t => (eVariationOn φ (Icc a t)).toReal
    have hfin : ∀ t ∈ Icc a b, eVariationOn φ (Icc a t) ≠ ⊤ := fun t ht =>
      ne_top_of_le_ne_top hbv (eVariationOn.mono φ (Icc_subset_Icc_right ht.2))
    have hV_mono : MonotoneOn V (Icc a b) := by
      intro x hx y hy hxy
      exact ENNReal.toReal_mono (hfin y hy) (eVariationOn.mono φ (Icc_subset_Icc_right hxy))
    have hV_a : V a = 0 := by
      simp [V, Icc_self, eVariationOn.subsingleton]
    have hV_diff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖φ y - φ x‖ ≤ V y - V x := by
      intro x hx y hy hxy
      have hadd : eVariationOn φ (Icc a y) = eVariationOn φ (Icc a x) + eVariationOn φ (Icc x y) := by
        simpa [inter_univ] using (eVariationOn.Icc_add_Icc φ hx.1 hxy (s := univ) (mem_univ x)).symm
      have hfin_xy : eVariationOn φ (Icc x y) ≠ ⊤ :=
        ne_top_of_le_ne_top hbv (eVariationOn.mono φ (Icc_subset_Icc hx.1 hy.2))
      have hdist_le : edist (φ x) (φ y) ≤ eVariationOn φ (Icc x y) :=
        eVariationOn.edist_le φ (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
      have hdist_toReal : ‖φ y - φ x‖ ≤ (eVariationOn φ (Icc x y)).toReal := by
        rw [← dist_eq_norm, dist_comm, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
        exact ENNReal.toReal_mono hfin_xy hdist_le
      have hV_sub : V y = V x + (eVariationOn φ (Icc x y)).toReal := by
        simp only [V, hadd, ENNReal.toReal_add (hfin x hx) hfin_xy]
      linarith
    have hV_mono_uIcc : MonotoneOn V (uIcc a b) := by rwa [uIcc_of_le hab]
    have hV_diff_ae : ∀ᵐ t ∂volume, t ∈ Icc a b → DifferentiableWithinAt ℝ V (Icc a b) t :=
      hV_mono.ae_differentiableWithinAt_of_mem
    have hnorm_le_derivV : ∀ᵐ t ∂volume, t ∈ uIoc a b → ‖deriv φ t‖ ≤ deriv V t := by
      filter_upwards [hdiff_ae, hV_diff_ae, hne_b] with t htφ htV htb htmem
      rw [uIoc_of_le hab] at htmem
      have ht_Ioo : t ∈ Ioo a b := ⟨htmem.1, lt_of_le_of_ne htmem.2 htb⟩
      have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_Ioo
      have hdφ : HasDerivAt φ (deriv φ t) t := (htφ (uIcc_of_le hab ▸ ht_Icc)).hasDerivAt
      have hdV : HasDerivAt V (deriv V t) t :=
        ((htV ht_Icc).differentiableAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt
      have hlim1 : Tendsto (fun r : ℝ => ‖slope φ t (t + r)‖) (𝓝[>] 0) (𝓝 ‖deriv φ t‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hdφ).norm.comp (tendsto_add_right_nhdsNE t)
      have hlim2 : Tendsto (fun r : ℝ => slope V t (t + r)) (𝓝[>] 0) (𝓝 (deriv V t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdV).comp (tendsto_add_right_nhdsNE t)
      refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
      have hIoo : Ioo (0 : ℝ) (b - t) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr ht_Ioo.2)
      filter_upwards [hIoo] with r hr
      have htr : t + r ∈ Icc a b := ⟨by linarith [ht_Ioo.1, hr.1], by linarith [hr.2]⟩
      have hstep := hV_diff t ht_Icc (t + r) htr (by linarith [hr.1])
      rw [slope_def_module, slope_def_field, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hstep hr.1.le
    have hint_le : ∫ t in a..b, ‖deriv φ t‖ ≤ ∫ t in a..b, deriv V t := by
      refine intervalIntegral.integral_mono_ae_restrict hab hderiv_int.norm
        hV_mono_uIcc.intervalIntegrable_deriv ?_
      rw [Filter.EventuallyLE, ← restrict_Ioc_eq_restrict_Icc, ← uIoc_of_le hab,
        ae_restrict_iff' measurableSet_uIoc]
      exact hnorm_le_derivV
    have hV_mem := hV_mono_uIcc.intervalIntegral_deriv_mem_uIcc
    have hV_nonneg : 0 ≤ V b - V a := by
      rw [hV_a, sub_zero]
      exact ENNReal.toReal_nonneg
    rw [uIcc_of_le hV_nonneg] at hV_mem
    have hreal_le : ∫ t in a..b, ‖deriv φ t‖ ≤ (eVariationOn φ (Icc a b)).toReal := by
      have := hV_mem.2
      rw [hV_a, sub_zero] at this
      exact hint_le.trans this
    calc
      ENNReal.ofReal (∫ t in a..b, ‖deriv φ t‖)
          ≤ ENNReal.ofReal (eVariationOn φ (Icc a b)).toReal := ENNReal.ofReal_le_ofReal hreal_le
      _ = eVariationOn φ (Icc a b) := ENNReal.ofReal_toReal hbv
  exact ⟨le_antisymm hle hge, hnorm_meas, hnorm_le_ae⟩

/-- Norm bound for `Fin.snoc` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
private lemma norm_toLp_snoc_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) r)‖ ≤ ‖x‖ + |r| := by
  have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) r)‖ ^ 2 =
      ‖x‖ ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
  have h1 : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) r)‖ ^ 2 ≤
      (‖x‖ + |r|) ^ 2 := by
    rw [hsq]
    have hmul : 0 ≤ 2 * ‖x‖ * |r| := by positivity
    nlinarith [sq_abs r]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) r)),
    norm_nonneg x, abs_nonneg r]

/-- Lipschitz bound for the lifted curve `lift γ h` on `[a, b]`. -/
private lemma lift_lipschitzOn {n : ℕ} {a b R : ℝ} {Lγ L : ℝ≥0}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ_lip : LipschitzOnWith Lγ γ (Icc a b))
    (hγ_ball : ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hh_lip : LipschitzOnWith L h (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :
    LipschitzOnWith (Lγ + L * Lγ) (OMA.S_mo_397004.lift γ h) (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hsub : OMA.S_mo_397004.lift γ h s - OMA.S_mo_397004.lift γ h t =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (γ s - γ t)) (h (γ s) - h (γ t))) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [OMA.S_mo_397004.lift]
    · intro k
      simp [OMA.S_mo_397004.lift]
  rw [dist_eq_norm, hsub]
  have h1 := norm_toLp_snoc_le (γ s - γ t) (h (γ s) - h (γ t))
  have h2 : ‖γ s - γ t‖ ≤ (Lγ : ℝ) * dist s t := by
    simpa [dist_eq_norm] using hγ_lip.dist_le_mul s hs t ht
  have h3 : |h (γ s) - h (γ t)| ≤ (L : ℝ) * ((Lγ : ℝ) * dist s t) := by
    have ha := hh_lip.dist_le_mul (γ s) (hγ_ball s hs) (γ t) (hγ_ball t ht)
    rw [Real.dist_eq, dist_eq_norm] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  push_cast
  linarith

/-- Derivative of the lifted curve `lift γ h` at a point where both `γ` and `h ∘ γ` are
differentiable. -/
private lemma hasDerivAt_lift {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hh : DifferentiableAt ℝ (h ∘ γ) t) :
    HasDerivAt (OMA.S_mo_397004.lift γ h)
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t)) (deriv (h ∘ γ) t))) t := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (γ s)) (h (γ s)))
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t)) (deriv (h ∘ γ) t)) t := by
    rw [hasDerivAt_pi]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      exact hh.hasDerivAt
    · intro k
      simp only [Fin.snoc_castSucc]
      exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact e.symm.hasFDerivAt.comp_hasDerivAt t hpi

end OMA_mo_397004

theorem OMA.solution : type_of% @OMA.S_mo_397004.main := by
  intro n a b hab γ hγ fSeq f hconvSeq hlimComp
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp [Set.Icc_self, eVariationOn.subsingleton]
  -- Step 1: f is convex on univ and continuous; uniform bound on closedBall 0 (R + 1)
  have hlimPt : ∀ x : EuclideanSpace ℝ (Fin n), Tendsto (fun i => fSeq i x) atTop (𝓝 (f x)) := by
    intro x
    have hu := hlimComp {x} isCompact_singleton
    exact hu.tendsto_at (mem_singleton x)
  have hconv_f : ConvexOn ℝ Set.univ f :=
    OMA_mo_397004.convexOn_of_tendsto_pointwise hconvSeq hlimPt
  have hcont_f : Continuous f :=
    continuousOn_univ.mp (hconv_f.continuousOn isOpen_univ)
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  set R : ℝ := max R₀ 0
  have hγ_ball : ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ t ht).trans (le_max_left _ _)
  have hcomp_big : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    isCompact_closedBall 0 (R + 1)
  obtain ⟨M₀, hM₀⟩ := hcomp_big.exists_bound_of_continuousOn hcont_f.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hbdd_f : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1), |f z| ≤ M := by
    intro z hz
    have := hM₀ z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left M₀ 0]
  have hev_bdd : ∀ᶠ i in atTop,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1), |fSeq i z| ≤ M := by
    have hu := Metric.tendstoUniformlyOn_iff.mp (hlimComp _ hcomp_big) 1 zero_lt_one
    filter_upwards [hu] with i hi z hz
    have h1 := hi z hz
    rw [Real.dist_eq] at h1
    have h2 := hM₀ z hz
    rw [Real.norm_eq_abs] at h2
    have h3 : |fSeq i z| ≤ |f z| + |f z - fSeq i z| := by
      have := abs_sub_abs_le_abs_sub (fSeq i z) (f z)
      rw [abs_sub_comm] at this
      linarith
    linarith [le_max_left M₀ 0]
  set L : ℝ≥0 := Real.toNNReal (2 * M)
  have hLip_f : LipschitzOnWith L f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    OMA_mo_397004.convexOn_lipschitzOn_closedBall hconv_f hM_nonneg hbdd_f
  have hev_Lip : ∀ᶠ i in atTop,
      LipschitzOnWith L (fSeq i) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    hev_bdd.mono fun i hi =>
      OMA_mo_397004.convexOn_lipschitzOn_closedBall (hconvSeq i) hM_nonneg hi
  -- Step 2: Lipschitz and quadratic chord bound for γ
  obtain ⟨Lγ, C, hC, hγ_lip, hchord⟩ := OMA_mo_397004.contDiffOn_lipschitz_and_chord hab_lt hγ
  -- Step 3: Semiconvexity and a.e. derivative convergence for fSeq i ∘ γ → f ∘ γ
  set α : ℝ := (L : ℝ) * C / 2
  let g : ℝ → ℝ := fun t => f (γ t) + α * t ^ 2
  let gSeq : ℕ → ℝ → ℝ := fun i t => fSeq i (γ t) + α * t ^ 2
  have hgSeq_conv : ∀ᶠ i in atTop, ConvexOn ℝ (Icc a b) (gSeq i) :=
    hev_Lip.mono fun i hi => OMA_mo_397004.semiconvex_comp hγ_ball hchord (hconvSeq i) hi
  have hsq_lip : ∃ Lq : ℝ≥0, LipschitzOnWith Lq (fun t : ℝ => α * t ^ 2) (Icc a b) := by
    have hcd : ContDiffOn ℝ 1 (fun t : ℝ => α * t ^ 2) (Icc a b) :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn
    obtain ⟨Kq, hKq⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcd.continuousOn_iteratedDerivWithin (m := 1) (by simp) (uniqueDiffOn_Icc hab_lt))
    refine ⟨Real.toNNReal (max Kq 0), ?_⟩
    apply Convex.lipschitzOnWith_of_nnnorm_derivWithin_le (convex_Icc a b)
      (hcd.differentiableOn (by simp))
    intro x hx
    have h1 : ‖derivWithin (fun t : ℝ => α * t ^ 2) (Icc a b) x‖ ≤ max Kq 0 := by
      have := hKq x hx
      rw [iteratedDerivWithin_one] at this
      exact this.trans (le_max_left _ _)
    exact_mod_cast (by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact h1 : (‖derivWithin (fun t : ℝ => α * t ^ 2) (Icc a b) x‖₊ : ℝ) ≤
        (Real.toNNReal (max Kq 0) : ℝ))
  obtain ⟨Lq, hLq⟩ := hsq_lip
  have hLip_comp : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith L h (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
      LipschitzOnWith (L * Lγ) (h ∘ γ) (Icc a b) := by
    intro h hh
    exact hh.comp hγ_lip hγ_ball
  have hbv_of_lip : ∀ {K : ℝ≥0} {u : ℝ → ℝ}, LipschitzOnWith K u (Icc a b) →
      BoundedVariationOn u (Icc a b) := by
    intro K u hu
    have h1 : eVariationOn u (Icc a b) ≤ (K : ENNReal) * eVariationOn id (Icc a b) :=
      hu.comp_eVariationOn_le (f := u) (g := id) (fun x hx => hx)
    rw [eVariationOn_id_Icc] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
  have hg_bv : BoundedVariationOn g (Icc a b) :=
    hbv_of_lip ((hLip_comp f hLip_f).add hLq)
  have hgSeq_bv : ∀ᶠ i in atTop, BoundedVariationOn (gSeq i) (Icc a b) :=
    hev_Lip.mono fun i hi => hbv_of_lip ((hLip_comp (fSeq i) hi).add hLq)
  have hg_lim : ∀ t ∈ Icc a b, Tendsto (fun i => gSeq i t) atTop (𝓝 (g t)) := by
    intro t _
    exact (hlimPt (γ t)).add tendsto_const_nhds
  have hderiv_g_ae : ∀ᵐ t ∂volume, t ∈ Ioo a b →
      Tendsto (fun i => deriv (gSeq i) t) atTop (𝓝 (deriv g t)) :=
    OMA_mo_397004.convexOn_deriv_tendsto_ae hab_lt hgSeq_conv hgSeq_bv hg_bv hg_lim
  -- Step 4: Translate to a.e. convergence of ‖deriv (lift γ (fSeq i)) t‖ → ‖deriv (lift γ f) t‖
  set L' : ℝ≥0 := Lγ + L * Lγ
  have hlift_f_lip : LipschitzOnWith L' (OMA.S_mo_397004.lift γ f) (Icc a b) :=
    OMA_mo_397004.lift_lipschitzOn hγ_lip hγ_ball hLip_f
  have hev_lift_lip : ∀ᶠ i in atTop, LipschitzOnWith L' (OMA.S_mo_397004.lift γ (fSeq i)) (Icc a b) :=
    hev_Lip.mono fun i hi => OMA_mo_397004.lift_lipschitzOn hγ_lip hγ_ball hi
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev_Lip
  have hdiff_fγ : ∀ᵐ t ∂volume, t ∈ uIcc a b → DifferentiableAt ℝ (f ∘ γ) t :=
    (uIcc_of_le hab_lt.le ▸ hbv_of_lip (hLip_comp f hLip_f)).ae_differentiableAt_of_mem_uIcc
  have hdiff_fSeqγ : ∀ᵐ t ∂volume, ∀ i : ℕ, i ≥ N0 → t ∈ uIcc a b →
      DifferentiableAt ℝ (fSeq i ∘ γ) t := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ≥ N0
    · have hbvi := hbv_of_lip (hLip_comp (fSeq i) (hN0 i hi))
      filter_upwards [(uIcc_of_le hab_lt.le ▸ hbvi).ae_differentiableAt_of_mem_uIcc] with t ht _ htm
      exact ht htm
    · exact Eventually.of_forall fun _ h => absurd h hi
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
  have hspeed_lim : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      Tendsto (fun i => ‖deriv (OMA.S_mo_397004.lift γ (fSeq i)) t‖) atTop
        (𝓝 ‖deriv (OMA.S_mo_397004.lift γ f) t‖) := by
    filter_upwards [hderiv_g_ae, hdiff_fγ, hdiff_fSeqγ, hne_b] with t htg htf htseq htb htmem
    rw [uIoc_of_le hab_lt.le] at htmem
    have ht_Ioo : t ∈ Ioo a b := ⟨htmem.1, lt_of_le_of_ne htmem.2 htb⟩
    have ht_uIcc : t ∈ uIcc a b := uIcc_of_le hab_lt.le ▸ Ioo_subset_Icc_self ht_Ioo
    have hγ1 : ContDiffOn ℝ 1 γ (Icc a b) := hγ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hγ_diff : DifferentiableAt ℝ γ t :=
      (hγ1.differentiableOn (by simp) t (Ioo_subset_Icc_self ht_Ioo)).differentiableAt
        (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
    have hq_diff : DifferentiableAt ℝ (fun s : ℝ => α * s ^ 2) t :=
      ((differentiable_pow 2).const_mul α).differentiableAt
    have hdg_eq : deriv g t = deriv (f ∘ γ) t + deriv (fun s : ℝ => α * s ^ 2) t :=
      ((htf ht_uIcc).hasDerivAt.add hq_diff.hasDerivAt).deriv
    have hdgSeq_eq : ∀ᶠ i in atTop,
        deriv (gSeq i) t = deriv (fSeq i ∘ γ) t + deriv (fun s : ℝ => α * s ^ 2) t := by
      refine eventually_atTop.mpr ⟨N0, fun i hi => ?_⟩
      exact ((htseq i hi ht_uIcc).hasDerivAt.add hq_diff.hasDerivAt).deriv
    have hcomp_lim : Tendsto (fun i => deriv (fSeq i ∘ γ) t) atTop (𝓝 (deriv (f ∘ γ) t)) := by
      have hsub := (htg ht_Ioo).sub tendsto_const_nhds (b := deriv (fun s : ℝ => α * s ^ 2) t)
      rw [hdg_eq, add_sub_cancel_right] at hsub
      refine hsub.congr' ?_
      filter_upwards [hdgSeq_eq] with i hi
      rw [hi, add_sub_cancel_right]
    have hlift_f_deriv : deriv (OMA.S_mo_397004.lift γ f) t =
        WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t)) (deriv (f ∘ γ) t)) :=
      (OMA_mo_397004.hasDerivAt_lift hγ_diff (htf ht_uIcc)).deriv
    have hlift_seq_deriv : ∀ᶠ i in atTop,
        deriv (OMA.S_mo_397004.lift γ (fSeq i)) t =
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t))
            (deriv (fSeq i ∘ γ) t)) := by
      refine eventually_atTop.mpr ⟨N0, fun i hi => ?_⟩
      exact (OMA_mo_397004.hasDerivAt_lift hγ_diff (htseq i hi ht_uIcc)).deriv
    have hvec_lim : Tendsto
        (fun i => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t))
          (deriv (fSeq i ∘ γ) t)))
        atTop (𝓝 (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t))
          (deriv (f ∘ γ) t)))) := by
      let e := (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv
      have hpi : Tendsto
          (fun i => Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t)) (deriv (fSeq i ∘ γ) t))
          atTop (𝓝 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (deriv γ t)) (deriv (f ∘ γ) t))) := by
        rw [tendsto_pi_nhds]
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hcomp_lim
        · intro k
          simp [Fin.snoc_castSucc]
      exact e.symm.continuous.continuousAt.tendsto.comp hpi
    have hnorm_lim := hvec_lim.norm
    rw [← hlift_f_deriv] at hnorm_lim
    refine hnorm_lim.congr' ?_
    filter_upwards [hlift_seq_deriv] with i hi
    rw [hi]
  -- Step 5: Dominated Convergence + arc length formula
  have hvar_f := OMA_mo_397004.lipschitzOn_eVariationOn_eq_integral_norm_deriv hab_lt.le hlift_f_lip
  have hev_var : ∀ᶠ i in atTop,
      eVariationOn (OMA.S_mo_397004.lift γ (fSeq i)) (Icc a b) =
        ENNReal.ofReal (∫ t in a..b, ‖deriv (OMA.S_mo_397004.lift γ (fSeq i)) t‖) ∧
      AEStronglyMeasurable (fun t => ‖deriv (OMA.S_mo_397004.lift γ (fSeq i)) t‖)
        (volume.restrict (uIoc a b)) ∧
      (∀ᵐ t ∂volume, t ∈ uIoc a b → ‖deriv (OMA.S_mo_397004.lift γ (fSeq i)) t‖ ≤ (L' : ℝ)) :=
    hev_lift_lip.mono fun i hi =>
      OMA_mo_397004.lipschitzOn_eVariationOn_eq_integral_norm_deriv hab_lt.le hi
  have hint_lim : Tendsto
      (fun i => ∫ t in a..b, ‖deriv (OMA.S_mo_397004.lift γ (fSeq i)) t‖)
      atTop (𝓝 (∫ t in a..b, ‖deriv (OMA.S_mo_397004.lift γ f) t‖)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (L' : ℝ))
    · exact hev_var.mono fun i hi => hi.2.1
    · exact hev_var.mono fun i hi => by
        filter_upwards [hi.2.2] with t ht htmem
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact ht htmem
    · exact intervalIntegrable_const
    · exact hspeed_lim
  have hofReal_lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim
  rw [hvar_f.1]
  refine hofReal_lim.congr' ?_
  exact hev_var.mono fun i hi => hi.1.symm
