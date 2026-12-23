import OMAStatements.S_mo_439931

namespace OMA.P_mo_439931

open OMA.S_mo_439931
open Filter MeasureTheory Set
open scoped Topology

variable {F : Type*} [NormedField F]

private def tailK (y : F) : G F :=
  ⟨!![0, -1; 1, y], by simp [Matrix.det_fin_two]⟩

private theorem continuous_lower : Continuous (lower : F → G F) := by
  change Continuous (fun x : F => (⟨!![1, 0; x, 1], _⟩ : G F))
  apply Continuous.subtype_mk
  fun_prop

private theorem continuous_tailK : Continuous (tailK : F → G F) := by
  change Continuous (fun y : F => (⟨!![0, -1; 1, y], _⟩ : G F))
  apply Continuous.subtype_mk
  fun_prop

private theorem lower_factor (u : Fˣ) :
    lower (u : F) = upper u⁻¹ 1 * tailK ((u : F)⁻¹) := by
  ext i j
  change (lower (u : F) : Matrix (Fin 2) (Fin 2) F) i j =
    ((upper u⁻¹ 1 : Matrix (Fin 2) (Fin 2) F) *
      (tailK ((u : F)⁻¹) : Matrix (Fin 2) (Fin 2) F)) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [lower, upper, tailK, Units.ne_zero]

private theorem rowNorm_pos (g : G F) : 0 < rowNorm g := by
  by_contra! h
  have h0 : g 1 0 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans h)
  have h1 : g 1 1 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans h)
  have hd := g.property
  change Matrix.det (g : Matrix (Fin 2) (Fin 2) F) = 1 at hd
  rw [Matrix.det_fin_two] at hd
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
  simp [h0, h1] at hd

private theorem rowNorm_upper (a : Fˣ) (b : F) (g : G F) :
    rowNorm (upper a b * g) = ‖(a : F)⁻¹‖ * rowNorm g := by
  have he (j : Fin 2) : (upper a b * g) 1 j = (a : F)⁻¹ * g 1 j := by
    change ((upper a b : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F)) 1 j =
      (a : F)⁻¹ * g 1 j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper]
  simp only [rowNorm, he, norm_mul]
  rw [mul_max_of_nonneg _ _ (norm_nonneg _)]

private theorem locallyConstant_rowNorm [IsUltrametricDist F] :
    IsLocallyConstant (rowNorm : G F → ℝ) := by
  have : IsUltrametricDist (F × F) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      change max ‖x.1 + y.1‖ ‖x.2 + y.2‖ ≤ max (max ‖x.1‖ ‖x.2‖) (max ‖y.1‖ ‖y.2‖)
      exact max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))
  let r : G F → F × F := fun g => (g 1 0, g 1 1)
  have hc : Continuous r := by
    dsimp [r]
    fun_prop
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro g
  have hb : ∀ᶠ h in 𝓝 g, r h ∈ Metric.ball (r g) (rowNorm g) :=
    hc.continuousAt.eventually (Metric.ball_mem_nhds _ (rowNorm_pos g))
  filter_upwards [hb] with h hh
  change dist (r h) (r g) < rowNorm g at hh
  rw [dist_eq_norm] at hh
  change ‖r h - r g‖ < ‖r g‖ at hh
  change ‖r h‖ = ‖r g‖
  rw [← sub_add_cancel (r h) (r g),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh.ne, max_eq_right hh.le]

private noncomputable def weight (χ : Fˣ →* ℂˣ) (s : ℂ) (a : Fˣ) : ℂ :=
  (‖(a : F)‖ : ℂ) * (χ a : ℂ) * Complex.exp (-s * (Real.log ‖(a : F)⁻¹‖ : ℂ))

private theorem twist_upper {χ : Fˣ →* ℂˣ} {f : G F → ℂ} (hf : IsSection χ f)
    (s : ℂ) (a : Fˣ) (b : F) (g : G F) :
    twist f s (upper a b * g) = weight χ s a * twist f s g := by
  rw [twist, rowNorm_upper, Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero (Units.ne_zero a)))
    (rowNorm_pos g).ne', hf.2]
  simp only [weight, twist, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem weight_mul (χ : Fˣ →* ℂˣ) (s : ℂ) (a b : Fˣ) :
    weight χ s (a * b) = weight χ s a * weight χ s b := by
  simp only [weight, Units.val_mul, map_mul, mul_inv, norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero (Units.ne_zero a)))
    (norm_ne_zero_iff.mpr (inv_ne_zero (Units.ne_zero b)))]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem tail_relation [IsUltrametricDist F] {χ : Fˣ →* ℂˣ} {f : G F → ℂ}
    (hf : IsSection χ f) (g : G F) (ρ : Fˣ) :
    ∀ᶠ x : F in Bornology.cobounded F, ∀ s : ℂ,
      twist f s (lower ((ρ : F) * x) * g) =
        weight χ s ρ⁻¹ * twist f s (lower x * g) := by
  let p : F → G F := fun y => tailK y * g
  have hp : Continuous p := continuous_tailK.mul continuous_const
  have hr : IsLocallyConstant (fun y => (rowNorm (p y), f (p y))) :=
    (locallyConstant_rowNorm.comp_continuous hp).prodMk (hf.1.comp_continuous hp)
  have hi : Tendsto (fun x : F => x⁻¹) (Bornology.cobounded F) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hi' : Tendsto (fun x : F => ((ρ : F) * x)⁻¹) (Bornology.cobounded F) (𝓝 0) := by
    simpa [mul_inv] using
      (hi.mul (tendsto_const_nhds (x := (ρ : F)⁻¹)))
  filter_upwards [hi.eventually (hr.eventually_eq 0), hi'.eventually (hr.eventually_eq 0),
    eventually_cobounded_le_norm (E := F) 1] with x hx hy hn
  have hx0 : x ≠ 0 := by
    intro he
    have hn0 : (1 : ℝ) ≤ 0 := by simpa [he] using hn
    exact (not_le_of_gt zero_lt_one) hn0
  let u := Units.mk0 x hx0
  intro s
  have he : twist f s (p (((ρ : F) * x)⁻¹)) = twist f s (p x⁻¹) := by
    have hrEq : rowNorm (p (((ρ : F) * x)⁻¹)) = rowNorm (p x⁻¹) :=
      congrArg Prod.fst (hy.trans hx.symm)
    have hfEq : f (p (((ρ : F) * x)⁻¹)) = f (p x⁻¹) :=
      congrArg Prod.snd (hy.trans hx.symm)
    simp only [twist, hrEq, hfEq]
  change twist f s (lower (↑(ρ * u) : F) * g) =
    weight χ s ρ⁻¹ * twist f s (lower (u : F) * g)
  rw [lower_factor (ρ * u), lower_factor u, mul_assoc, mul_assoc,
    twist_upper hf, twist_upper hf, mul_inv, weight_mul, mul_assoc]
  exact congrArg (fun z => weight χ s ρ⁻¹ * (weight χ s u⁻¹ * z)) he

variable [MeasurableSpace F] [BorelSpace F]

private theorem entire_compact_integral {μ : Measure F} [IsFiniteMeasureOnCompacts μ]
    {K : Set F} (hK : IsCompact K) {p : F → ℝ × ℂ} (hp : IsLocallyConstant p) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ x in K, Complex.exp (-s * (Real.log (p x).1 : ℂ)) * (p x).2 ∂μ) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  let pK : K → ℝ × ℂ := fun x => p x
  have hfin : (range pK).Finite := (hp.comp_continuous continuous_subtype_val).range_finite
  let t := hfin.toFinset
  let c (s : ℂ) (v : ℝ × ℂ) : ℂ := Complex.exp (-s * (Real.log v.1 : ℂ)) * v.2
  let cell (v : ℝ × ℂ) : Set F := {x | p x = v}
  have hm (v : ℝ × ℂ) : MeasurableSet (cell v) := (hp.isOpen_fiber v).measurableSet
  have he (s : ℂ) :
      (∫ x in K, c s (p x) ∂μ) =
        ∑ v ∈ t, (((μ.restrict K).real (cell v) : ℝ) : ℂ) * c s v := by
    calc
      (∫ x in K, c s (p x) ∂μ) =
          ∫ x in K, ∑ v ∈ t, (cell v).indicator (fun _ => c s v) x ∂μ := by
        apply setIntegral_congr_fun hK.measurableSet
        intro x hx
        change c s (p x) = ∑ v ∈ t, (cell v).indicator (fun _ => c s v) x
        rw [Finset.sum_eq_single (p x)]
        · simp [cell]
        · intro v _ hv
          simp [cell, Ne.symm hv]
        · intro h
          exact (h (hfin.mem_toFinset.mpr ⟨⟨x, hx⟩, rfl⟩)).elim
      _ = _ := by
        rw [integral_finsetSum t (fun v _ => (integrable_const (c s v)).indicator (hm v))]
        apply Finset.sum_congr rfl
        intro v _
        rw [integral_indicator_const _ (hm v)]
        rfl
  change Differentiable ℂ (fun s => ∫ x in K, c s (p x) ∂μ)
  simp_rw [he]
  apply Differentiable.fun_sum
  intro v _
  dsimp [c]
  fun_prop

omit [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_twist_section {f : G F → ℂ} (hf : IsLocallyConstant f)
    [IsUltrametricDist F] (s : ℂ) : Continuous (twist f s) :=
  ((locallyConstant_rowNorm.prodMk hf).comp
    (fun v => Complex.exp (-s * (Real.log v.1 : ℂ)) * v.2)).continuous

omit [MeasurableSpace F] [BorelSpace F] in
private theorem differentiable_twist (f : G F → ℂ) (g : G F) :
    Differentiable ℂ (fun s => twist f s g) := by
  unfold twist
  fun_prop

omit [MeasurableSpace F] [BorelSpace F] in
private theorem differentiable_weight (χ : Fˣ →* ℂˣ) (a : Fˣ) :
    Differentiable ℂ (fun s => weight χ s a) := by
  unfold weight
  fun_prop

private theorem solution : type_of% @OMA.S_mo_439931.main := by
  intro F _ _ _ _ _ μ _ ρ hq hscale χ _ sameBorel
  cases sameBorel with
  | true =>
    refine ⟨1, one_ne_zero, fun f _ g => ⟨fun s => twist f s g, differentiable_twist f g, ?_⟩⟩
    intro s _
    simp
  | false =>
    let q := ‖(ρ : F)‖
    have hq0 : 0 < q := zero_lt_one.trans hq
    let a : Polynomial ℂ := 1 - Polynomial.C (χ ρ⁻¹ : ℂ) * Polynomial.X
    have ha : a ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
      simp [a] at h0
    refine ⟨a, ha, ?_⟩
    intro f hf g
    let A : F → G F := fun x => lower ((ρ : F) * x) * g
    let B : F → G F := fun x => lower x * g
    have hA : Continuous A := (continuous_lower.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hB : Continuous B := continuous_lower.mul continuous_const
    obtain ⟨K, hK, htail⟩ := Filter.mem_cocompact.mp
      (Metric.cobounded_eq_cocompact (α := F) ▸ tail_relation hf g ρ)
    let M (s : ℂ) : ℂ := weight χ s ρ⁻¹
    let H (s : ℂ) : ℂ :=
      (q : ℂ) * ((∫ x in K, twist f s (A x) ∂μ) - M s * (∫ x in K, twist f s (B x) ∂μ))
    have hentire (L : F → G F) (hL : Continuous L) :
        Differentiable ℂ (fun s => ∫ x in K, twist f s (L x) ∂μ) :=
      entire_compact_integral hK ((locallyConstant_rowNorm.prodMk hf.1).comp_continuous hL)
    refine ⟨H, ((differentiable_const _).mul ((hentire A hA).sub
      ((differentiable_weight χ ρ⁻¹).mul (hentire B hB)))), ?_⟩
    intro s hs
    specialize hs rfl
    simp only [Bool.false_eq_true, if_false]
    have hm : Measurable (fun x : F => (ρ : F) * x) :=
      (continuous_const.mul continuous_id).measurable
    have hBsm : StronglyMeasurable (fun x => twist f s (B x)) :=
      ((continuous_twist_section hf.1 s).comp hB).stronglyMeasurable
    have hAi : Integrable (fun x => twist f s (A x)) μ := by
      apply (integrable_map_measure hBsm.aestronglyMeasurable hm.aemeasurable).mp
      rw [hscale]
      exact hs.smul_measure ENNReal.ofReal_ne_top
    have hmap :
        (∫ x, twist f s (A x) ∂μ) = (q : ℂ)⁻¹ * (∫ x, twist f s (B x) ∂μ) := by
      rw [← integral_map hm.aemeasurable hBsm.aestronglyMeasurable, hscale, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))]
      simp [q, Complex.real_smul]
    let D : F → ℂ := fun x => twist f s (A x) - M s * twist f s (B x)
    have hD : (∫ x, D x ∂μ) = ∫ x in K, D x ∂μ := by
      rw [← integral_indicator hK.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp [hx]
      · have h := htail (show x ∈ Kᶜ from hx) s
        simpa [D, A, B, M, hx] using sub_eq_zero.mpr h
    have hBi : Integrable (fun x => M s * twist f s (B x)) μ := hs.const_mul _
    have hleft : (∫ x, D x ∂μ) =
        (q : ℂ)⁻¹ * (∫ x, twist f s (B x) ∂μ) - M s * (∫ x, twist f s (B x) ∂μ) := by
      unfold D
      rw [integral_sub hAi hBi, integral_const_mul, hmap]
    have hright : (∫ x in K, D x ∂μ) =
        (∫ x in K, twist f s (A x) ∂μ) - M s * (∫ x in K, twist f s (B x) ∂μ) := by
      unfold D
      rw [integral_sub hAi.integrableOn hBi.integrableOn, integral_const_mul]
    have hM : M s = (q : ℂ)⁻¹ * (χ ρ⁻¹ : ℂ) * parameter q s := by
      simp [M, weight, parameter, q, norm_inv]
    rw [show H s = (q : ℂ) * (∫ x in K, D x ∂μ) by rw [hright],
      ← hD, hleft, hM]
    simp only [a, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, B]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    field_simp
    ring

end OMA.P_mo_439931

theorem OMA.solution : type_of% @OMA.S_mo_439931.main :=
  OMA.P_mo_439931.solution
