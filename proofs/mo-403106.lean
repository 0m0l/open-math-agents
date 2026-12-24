import OMAStatements.S_mo_403106
import Mathlib

private lemma deriv_catenoid {c : ℝ} (hc : c ≠ 0) (z : ℝ) :
    deriv (fun w => c * Real.cosh (w / c)) z = Real.sinh (z / c) := by
  have h1 : HasDerivAt (fun w : ℝ => w / c) (1 / c) z := (hasDerivAt_id' z).div_const c
  have h2 : HasDerivAt (Real.cosh ∘ fun w : ℝ => w / c) (Real.sinh (z / c) * (1 / c)) z :=
    (Real.hasDerivAt_cosh (z / c)).comp z h1
  have h3 := h2.const_mul c
  have h4 : c * (Real.sinh (z / c) * (1 / c)) = Real.sinh (z / c) := by field_simp [hc]
  exact (h3.congr_deriv h4).deriv

private lemma hasDerivAt_g (t : ℝ) :
    HasDerivAt (fun x => x / Real.cosh x) ((1 - t * Real.tanh t) / Real.cosh t) t := by
  have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have h := (hasDerivAt_id' t).div (Real.hasDerivAt_cosh t) hch
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]

private lemma hasDerivAt_f (t : ℝ) :
    HasDerivAt (fun x => x / (Real.cosh x) ^ 2 + Real.tanh x)
      (2 * (1 - t * Real.tanh t) / (Real.cosh t) ^ 2) t := by
  have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have hpow : HasDerivAt (fun x => (Real.cosh x) ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
    have h := (Real.hasDerivAt_cosh t).pow 2
    exact h.congr_deriv (by ring)
  have h1 := (hasDerivAt_id' t).div hpow (pow_ne_zero 2 hch)
  have h2 : HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
    have hcongr := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      Real.tanh_eq_sinh_div_cosh x)
    refine hcongr.congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq t
    field_simp [hch]
    linarith
  refine (h1.add h2).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]
  ring

private lemma hasDerivAt_u (t : ℝ) :
    HasDerivAt (fun x => x * Real.tanh x) (Real.tanh t + t / (Real.cosh t) ^ 2) t := by
  have hch : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have htanh : HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch
    have hcongr := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      Real.tanh_eq_sinh_div_cosh x)
    refine hcongr.congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq t
    field_simp [hch]
    linarith
  refine ((hasDerivAt_id' t).mul htanh).congr_deriv ?_
  ring

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)

private lemma tanh_lt_one (t : ℝ) : Real.tanh t < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have := Real.exp_pos (-t)
  linarith

private lemma tanh_gt_half_at_two : (1 / 2 : ℝ) < Real.tanh 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos 2), Real.sinh_eq, Real.cosh_eq]
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hneg : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  rw [hneg]
  have hpos : 0 < Real.exp 2 := Real.exp_pos 2
  have hinv : (Real.exp 2)⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num; exact he2
  linarith

private lemma f_gt_one_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1 < t / (Real.cosh t) ^ 2 + Real.tanh t := by
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsub : 1 - Real.sinh t / Real.cosh t = Real.exp (-t) / Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq]
    field_simp [ne_of_gt hch]
    linarith
  have hpos : 0 < t / (Real.cosh t) ^ 2 - (1 - Real.sinh t / Real.cosh t) := by
    rw [hsub]
    have heq : t / (Real.cosh t) ^ 2 - Real.exp (-t) / Real.cosh t =
        (t - Real.exp (-t) * Real.cosh t) / (Real.cosh t) ^ 2 := by
      field_simp [ne_of_gt hch]
    rw [heq]
    refine div_pos ?_ (pow_pos hch 2)
    have hprod : Real.exp (-t) * Real.cosh t = (1 + Real.exp (-(2 * t))) / 2 := by
      rw [Real.cosh_eq]
      calc Real.exp (-t) * ((Real.exp t + Real.exp (-t)) / 2)
          = (Real.exp (-t) * Real.exp t + Real.exp (-t) * Real.exp (-t)) / 2 := by ring
        _ = (1 + Real.exp (-(2 * t))) / 2 := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num; ring_nf
    have hlt1 : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_403106.main := by
  dsimp only
  let g : ℝ → ℝ := fun t => t / Real.cosh t
  let f : ℝ → ℝ := fun t => t / (Real.cosh t) ^ 2 + Real.tanh t
  have hODE : ∀ c : ℝ, c ≠ 0 → ∀ z : ℝ,
      let r : ℝ → ℝ := fun w => c * Real.cosh (w / c)
      r z * deriv (deriv r) z = 1 + (deriv r z) ^ 2 := by
    intro c hc z r
    have hd1 : deriv r = fun w => Real.sinh (w / c) := funext fun w => deriv_catenoid hc w
    have hd2 : deriv (deriv r) z = Real.cosh (z / c) / c := by
      rw [hd1]
      have h1 : HasDerivAt (fun w : ℝ => w / c) (1 / c) z := (hasDerivAt_id' z).div_const c
      have h2 := (Real.hasDerivAt_sinh (z / c)).comp z h1
      exact (h2.congr_deriv (by ring)).deriv
    rw [hd2, show deriv r z = Real.sinh (z / c) from congrFun hd1 z]
    dsimp only [r]
    have hmul : c * Real.cosh (z / c) * (Real.cosh (z / c) / c) = (Real.cosh (z / c)) ^ 2 := by
      field_simp [hc]
    rw [hmul]
    linarith [Real.cosh_sq_sub_sinh_sq (z / c)]
  have hArea : ∀ c h : ℝ, 0 < c → 0 < h →
      (∫ z in (-h)..h,
        2 * Real.pi * (c * Real.cosh (z / c)) *
          Real.sqrt (1 + (deriv (fun w => c * Real.cosh (w / c)) z) ^ 2)) =
      2 * Real.pi * (c * Real.cosh (h / c)) ^ 2 * f (h / c) := by
    intro c h hc hh
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hch : Real.cosh (h / c) ≠ 0 := ne_of_gt (Real.cosh_pos (h / c))
    let F : ℝ → ℝ := fun z => Real.pi * c * (z + c * Real.sinh (z / c) * Real.cosh (z / c))
    have hderivF : ∀ z ∈ Set.uIcc (-h) h,
        HasDerivAt F (2 * Real.pi * (c * Real.cosh (z / c)) *
          Real.sqrt (1 + (deriv (fun w => c * Real.cosh (w / c)) z) ^ 2)) z := by
      intro z _
      rw [deriv_catenoid hc_ne z]
      have hsq : 1 + (Real.sinh (z / c)) ^ 2 = (Real.cosh (z / c)) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (z / c)]
      rw [hsq, Real.sqrt_sq (le_of_lt (Real.cosh_pos (z / c)))]
      have hdiv : HasDerivAt (fun w : ℝ => w / c) (1 / c) z := (hasDerivAt_id' z).div_const c
      have hs : HasDerivAt (Real.sinh ∘ fun w : ℝ => w / c) (Real.cosh (z / c) * (1 / c)) z :=
        (Real.hasDerivAt_sinh (z / c)).comp z hdiv
      have hcs : HasDerivAt (Real.cosh ∘ fun w : ℝ => w / c) (Real.sinh (z / c) * (1 / c)) z :=
        (Real.hasDerivAt_cosh (z / c)).comp z hdiv
      have hprod : HasDerivAt (fun w : ℝ => c * Real.sinh (w / c) * Real.cosh (w / c))
          ((Real.cosh (z / c)) ^ 2 + (Real.sinh (z / c)) ^ 2) z := by
        have h := (hs.const_mul c).mul hcs
        refine h.congr_deriv ?_
        simp only [Function.comp_apply]
        field_simp [hc_ne]
      have htot := ((hasDerivAt_id' z).add hprod).const_mul (Real.pi * c)
      refine htot.congr_deriv ?_
      have hid := Real.cosh_sq_sub_sinh_sq (z / c)
      have h2ch : 1 + ((Real.cosh (z / c)) ^ 2 + (Real.sinh (z / c)) ^ 2) =
          2 * (Real.cosh (z / c)) ^ 2 := by linarith
      rw [h2ch]; ring
    have hcont : Continuous (fun z : ℝ => 2 * Real.pi * (c * Real.cosh (z / c)) *
        Real.sqrt (1 + (deriv (fun w => c * Real.cosh (w / c)) z) ^ 2)) := by
      have heq : (fun z : ℝ => 2 * Real.pi * (c * Real.cosh (z / c)) *
          Real.sqrt (1 + (deriv (fun w => c * Real.cosh (w / c)) z) ^ 2)) =
          fun z : ℝ => 2 * Real.pi * c * (Real.cosh (z / c)) ^ 2 := by
        funext z
        rw [deriv_catenoid hc_ne z]
        have hsq : 1 + (Real.sinh (z / c)) ^ 2 = (Real.cosh (z / c)) ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq (z / c)]
        rw [hsq, Real.sqrt_sq (le_of_lt (Real.cosh_pos (z / c)))]
        ring
      rw [heq]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivF (hcont.intervalIntegrable _ _)]
    dsimp only [F, f]
    rw [neg_div, Real.sinh_neg, Real.cosh_neg, Real.tanh_eq_sinh_div_cosh]
    field_simp [hch, hc_ne]
    ring
  -- Find unique t_max > 1 with t_max * tanh t_max = 1
  let u : ℝ → ℝ := fun t => t * Real.tanh t
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_u x).continuousAt
  have hu_strict : StrictMonoOn u (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hu_cont.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_u x).deriv]
    linarith [tanh_pos_of_pos hx, div_pos hx (pow_pos (Real.cosh_pos x) 2)]
  have hu1 : u 1 < 1 := by
    dsimp only [u]; linarith [tanh_lt_one 1]
  have hu2 : 1 < u 2 := by
    dsimp only [u]; linarith [tanh_gt_half_at_two]
  have hmem_u : (1 : ℝ) ∈ Set.Icc (u 1) (u 2) := ⟨le_of_lt hu1, le_of_lt hu2⟩
  obtain ⟨t_max, htmax_mem, htmax_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hu_cont.continuousOn hmem_u
  have htmax_gt1 : 1 < t_max := lt_of_le_of_ne htmax_mem.1 fun heq => by
    rw [← heq] at htmax_eq; linarith
  have htmax_pos : 0 < t_max := by linarith
  -- Sign of 1 - t * tanh t
  have hsign_lt : ∀ t : ℝ, 0 ≤ t → t < t_max → 0 < 1 - u t := fun t ht hlt => by
    have := hu_strict ht (le_of_lt htmax_pos) hlt
    linarith [htmax_eq]
  have hsign_gt : ∀ t : ℝ, t_max < t → 1 - u t < 0 := fun t hgt => by
    have ht0 : 0 ≤ t := le_of_lt (lt_trans htmax_pos hgt)
    have := hu_strict (le_of_lt htmax_pos) ht0 hgt
    linarith [htmax_eq]
  -- Strict monotonicity of g on [0, t_max] and strict antitonicity on [t_max, ∞)
  have hg_cont : Continuous g := by
    exact continuous_id.div Real.continuous_cosh fun x => ne_of_gt (Real.cosh_pos x)
  have hg_strict_inc : StrictMonoOn g (Set.Icc 0 t_max) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_max) hg_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_g x).deriv]
    exact div_pos (hsign_lt x (le_of_lt hx.1) hx.2) (Real.cosh_pos x)
  have hg_strict_dec : StrictAntiOn g (Set.Ici t_max) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t_max) hg_cont.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_g x).deriv]
    exact div_neg_of_neg_of_pos (hsign_gt x hx) (Real.cosh_pos x)
  have hg_max : ∀ t : ℝ, 0 < t → t ≠ t_max → g t < g t_max := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hg_strict_inc ⟨le_of_lt ht, le_of_lt hlt⟩ ⟨le_of_lt htmax_pos, le_rfl⟩ hlt
    · exact hg_strict_dec (le_rfl : t_max ≤ t_max) (le_of_lt hgt) hgt
  -- Strict monotonicity of f on [0, t_max] and unique root t₀ ∈ (0, t_max) of f t = 1
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => t / (Real.cosh t) ^ 2) :=
      continuous_id.div (Real.continuous_cosh.pow 2) fun x => pow_ne_zero 2 (ne_of_gt (Real.cosh_pos x))
    have h2 : Continuous Real.tanh := by
      rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x => ne_of_gt (Real.cosh_pos x)
    exact h1.add h2
  have hf_strict_inc : StrictMonoOn f (Set.Icc 0 t_max) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_max) hf_cont.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_f x).deriv]
    exact div_pos (by linarith [hsign_lt x (le_of_lt hx.1) hx.2]) (pow_pos (Real.cosh_pos x) 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 1 < f 1 := f_gt_one_of_ge_one le_rfl
  obtain ⟨t₀, ht0_mem, ht0_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf_cont.continuousOn ⟨by linarith, le_of_lt hf1⟩
  have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht0_mem.1 fun heq => by
    rw [← heq] at ht0_eq; linarith
  have ht0_lt_1 : t₀ < 1 := lt_of_le_of_ne ht0_mem.2 fun heq => by
    rw [heq] at ht0_eq; linarith
  have ht0_lt_max : t₀ < t_max := lt_trans ht0_lt_1 htmax_gt1
  have ht0_uniq : ∀ t : ℝ, 0 < t → f t = 1 → t = t₀ := by
    intro t ht hft
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hf_strict_inc ⟨le_of_lt ht, le_of_lt (lt_trans hlt ht0_lt_max)⟩
        ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ hlt
      linarith
    · by_cases hle : t ≤ t_max
      · have := hf_strict_inc ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ ⟨le_of_lt ht, hle⟩ hgt
        linarith
      · have hgt1 : 1 ≤ t := by linarith
        linarith [f_gt_one_of_ge_one hgt1]
  have hf_gt_one_of_gt : ∀ t : ℝ, t₀ < t → 1 < f t := by
    intro t ht
    by_cases hle : t ≤ t_max
    · have := hf_strict_inc ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ ⟨by linarith, hle⟩ ht
      linarith
    · exact f_gt_one_of_ge_one (by linarith)
  have hf_lt_one_of_lt : ∀ t : ℝ, 0 < t → t < t₀ → f t < 1 := by
    intro t ht hlt
    have := hf_strict_inc ⟨le_of_lt ht, le_of_lt (lt_trans hlt ht0_lt_max)⟩
      ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ hlt
    linarith
  refine ⟨hODE, hArea, t_max, t₀, htmax_gt1, htmax_eq, hg_max, ht0_pos, ht0_lt_max,
    ht0_eq, ht0_uniq, ?_⟩
  intro R hR
  let h₀ := R * g t₀
  let c₀ := R / Real.cosh t₀
  have hgt0_pos : 0 < g t₀ := div_pos ht0_pos (Real.cosh_pos t₀)
  have hh0_pos : 0 < h₀ := mul_pos hR hgt0_pos
  have hc0_pos : 0 < c₀ := div_pos hR (Real.cosh_pos t₀)
  have hc0_span : c₀ * Real.cosh (h₀ / c₀) = R := by
    have hdiv : h₀ / c₀ = t₀ := by
      dsimp only [h₀, c₀, g]
      field_simp [ne_of_gt hR, ne_of_gt (Real.cosh_pos t₀)]
    rw [hdiv]
    dsimp only [c₀]
    exact div_mul_cancel₀ R (ne_of_gt (Real.cosh_pos t₀))
  have hc0_area : (∫ z in (-h₀)..h₀,
      2 * Real.pi * (c₀ * Real.cosh (z / c₀)) *
        Real.sqrt (1 + (deriv (fun w => c₀ * Real.cosh (w / c₀)) z) ^ 2)) =
      2 * Real.pi * R ^ 2 := by
    rw [hArea c₀ h₀ hc0_pos hh0_pos, hc0_span]
    have hdiv : h₀ / c₀ = t₀ := by
      dsimp only [h₀, c₀, g]
      field_simp [ne_of_gt hR, ne_of_gt (Real.cosh_pos t₀)]
    rw [hdiv, ht0_eq, mul_one]
  refine ⟨hh0_pos, hc0_pos, hc0_span, hc0_area, ?_, ?_, ?_, ?_⟩
  -- Other spanning catenoid at h₀ has strictly larger area
  · intro c hc hc_ne hspan
    have ht_pos : 0 < h₀ / c := div_pos hh0_pos hc
    have hgt_eq : g (h₀ / c) = g t₀ := by
      dsimp only [g]
      have : Real.cosh (h₀ / c) = R / c := by
        rw [eq_div_iff (ne_of_gt hc), mul_comm]; exact hspan
      rw [this]
      calc (h₀ / c) / (R / c) = h₀ / R := by field_simp [ne_of_gt hc, ne_of_gt hR]
        _ = g t₀ := by dsimp only [h₀]; exact mul_div_cancel_left₀ _ (ne_of_gt hR)
    have ht_ne : h₀ / c ≠ t₀ := by
      intro heq
      apply hc_ne
      rw [heq] at hspan
      rw [eq_div_iff (ne_of_gt (Real.cosh_pos t₀))]; exact hspan
    have ht_gt : t₀ < h₀ / c := by
      by_contra hle
      push Not at hle
      have hlt : h₀ / c < t₀ := lt_of_le_of_ne hle ht_ne
      have := hg_strict_inc ⟨le_of_lt ht_pos, le_of_lt (lt_trans hlt ht0_lt_max)⟩
        ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ hlt
      linarith
    rw [hArea c h₀ hc hh0_pos, hspan]
    have hpos : 0 < 2 * Real.pi * R ^ 2 := by positivity
    nlinarith [hpos, hf_gt_one_of_gt _ ht_gt]
  -- For 0 < h < h₀, there exists a spanning catenoid with strictly smaller area
  · intro h hh hh_lt
    have hr_pos : 0 < h / R := div_pos hh hR
    have hr_lt : h / R < g t₀ := by
      rw [div_lt_iff₀ hR]; linarith [hh_lt]
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_of_lt ht0_pos)
      hg_cont.continuousOn (show h / R ∈ Set.Icc (g 0) (g t₀) from ⟨by simp [g, le_of_lt hr_pos], le_of_lt hr_lt⟩)
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun heq => by
      rw [← heq] at ht_eq; simp [g] at ht_eq; linarith
    have ht_lt : t < t₀ := lt_of_le_of_ne ht_mem.2 fun heq => by
      rw [heq] at ht_eq; linarith
    let c := R / Real.cosh t
    have hc_pos : 0 < c := div_pos hR (Real.cosh_pos t)
    have hdiv : h / c = t := by
      dsimp only [c]
      have h1 : h = R * (t / Real.cosh t) := by
        have h' : h / R = t / Real.cosh t := ht_eq.symm
        have hmul := congrArg (fun x => R * x) h'
        have hRne : R ≠ 0 := ne_of_gt hR
        field_simp [hRne] at hmul
        rw [← mul_div_assoc]
        exact (eq_div_iff (ne_of_gt (Real.cosh_pos t))).mpr hmul
      rw [h1]; field_simp [ne_of_gt hR, ne_of_gt (Real.cosh_pos t)]
    have hspan : c * Real.cosh (h / c) = R := by
      rw [hdiv]; dsimp only [c]; exact div_mul_cancel₀ R (ne_of_gt (Real.cosh_pos t))
    refine ⟨c, hc_pos, hspan, ?_⟩
    rw [hArea c h hc_pos hh, hspan, hdiv]
    have hpos : 0 < 2 * Real.pi * R ^ 2 := by positivity
    nlinarith [hpos, hf_lt_one_of_lt t ht_pos ht_lt]
  -- For h₀ < h ≤ R * g t_max, every spanning catenoid has strictly larger area
  · intro h hh_gt _ c hc hspan
    have hh_pos : 0 < h := lt_trans hh0_pos hh_gt
    have ht_pos : 0 < h / c := div_pos hh_pos hc
    have hgt_gt : g t₀ < g (h / c) := by
      dsimp only [g]
      have : Real.cosh (h / c) = R / c := by
        rw [eq_div_iff (ne_of_gt hc), mul_comm]; exact hspan
      rw [this]
      have h1 : (h / c) / (R / c) = h / R := by field_simp [ne_of_gt hc, ne_of_gt hR]
      rw [h1, lt_div_iff₀ hR]; linarith [hh_gt]
    have ht_gt : t₀ < h / c := by
      by_contra hle
      push Not at hle
      have := hg_strict_inc.monotoneOn ⟨le_of_lt ht_pos, le_trans hle (le_of_lt ht0_lt_max)⟩
        ⟨le_of_lt ht0_pos, le_of_lt ht0_lt_max⟩ hle
      linarith
    rw [hArea c h hc hh_pos, hspan]
    have hpos : 0 < 2 * Real.pi * R ^ 2 := by positivity
    nlinarith [hpos, hf_gt_one_of_gt _ ht_gt]
  -- For h > R * g t_max, no spanning catenoid exists
  · intro h hh_gt ⟨c, hc, hspan⟩
    have hh_pos : 0 < h := lt_trans (mul_pos hR (div_pos htmax_pos (Real.cosh_pos t_max))) hh_gt
    have ht_pos : 0 < h / c := div_pos hh_pos hc
    have hgt_eq : g (h / c) = h / R := by
      dsimp only [g]
      have : Real.cosh (h / c) = R / c := by
        rw [eq_div_iff (ne_of_gt hc), mul_comm]; exact hspan
      rw [this]; field_simp [ne_of_gt hc, ne_of_gt hR]
    have hle : g (h / c) ≤ g t_max := by
      by_cases heq : h / c = t_max
      · rw [heq]
      · exact le_of_lt (hg_max (h / c) ht_pos heq)
    rw [hgt_eq, div_le_iff₀ hR] at hle
    linarith
