import OMAStatements.S_arxiv_2401_02108
import Mathlib

open OMA.S_arxiv_2401_02108

private lemma vel_scaleCurve (β : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    vel (scaleCurve β γ) t = (β * (vel γ t).1, β * (vel γ t).2) := by
  unfold vel scaleCurve
  simp [deriv_const_mul_field]

private lemma acc_scaleCurve (β : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    acc (scaleCurve β γ) t = (β * (acc γ t).1, β * (acc γ t).2) := by
  unfold acc
  have h1 : (fun s => (vel (scaleCurve β γ) s).1) = fun s => β * (vel γ s).1 := by
    funext s; rw [vel_scaleCurve]
  have h2 : (fun s => (vel (scaleCurve β γ) s).2) = fun s => β * (vel γ s).2 := by
    funext s; rw [vel_scaleCurve]
  rw [h1, h2]
  simp [deriv_const_mul_field]

private lemma normSq2_scale (β : ℝ) (u : ℝ × ℝ) :
    normSq2 (β * u.1, β * u.2) = β ^ 2 * normSq2 u := by
  unfold normSq2; ring

private lemma speed_scaleCurve {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    speed (scaleCurve β γ) t = β * speed γ t := by
  unfold speed
  rw [vel_scaleCurve, normSq2_scale, Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]

private lemma outNormal_scaleCurve {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    outNormal (scaleCurve β γ) t = outNormal γ t := by
  unfold outNormal
  rw [vel_scaleCurve, speed_scaleCurve hβ]
  apply Prod.ext
  · dsimp only; rw [mul_div_mul_left _ _ hβ.ne']
  · dsimp only; rw [show -(β * (vel γ t).1) = β * -(vel γ t).1 by ring,
      mul_div_mul_left _ _ hβ.ne']

private lemma curv_scaleCurve {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    curv (scaleCurve β γ) t = β⁻¹ * curv γ t := by
  unfold curv
  rw [vel_scaleCurve, acc_scaleCurve, speed_scaleCurve hβ]
  have hcross : cross2 (β * (vel γ t).1, β * (vel γ t).2) (β * (acc γ t).1, β * (acc γ t).2) =
      β ^ 2 * cross2 (vel γ t) (acc γ t) := by
    unfold cross2; ring
  rw [hcross]
  by_cases hs : speed γ t = 0
  · simp [hs]
  · field_simp [hβ.ne', hs]

private lemma area_scaleCurve (β : ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    area (scaleCurve β γ) a b = β ^ 2 * area γ a b := by
  unfold area
  have hfun : (fun t => cross2 (scaleCurve β γ t) (vel (scaleCurve β γ) t)) =
      fun t => β ^ 2 * cross2 (γ t) (vel γ t) := by
    funext t
    rw [vel_scaleCurve]
    unfold scaleCurve cross2; ring
  rw [hfun, intervalIntegral.integral_const_mul]; ring

private lemma greenD1_scale {β : ℝ} (hβ : 0 < β) (x y nx : ℝ × ℝ) :
    greenD1 (β * x.1, β * x.2) (β * y.1, β * y.2) nx = β⁻¹ * greenD1 x y nx := by
  unfold greenD1 dot2 normSq2
  dsimp only
  by_cases hz : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = 0
  · have h1 : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 = 0 := by
      have : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 =
          β ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
      rw [this, hz, mul_zero]
    simp [hz, h1]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hz' : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 =
        β ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
    rw [hz']
    field_simp [hβ.ne', hz, hpi]

private lemma greenD2_scale {β : ℝ} (hβ : 0 < β) (x y nx ny : ℝ × ℝ) :
    greenD2 (β * x.1, β * x.2) (β * y.1, β * y.2) nx ny = β ^ (-2 : ℤ) * greenD2 x y nx ny := by
  unfold greenD2 dot2 normSq2
  dsimp only
  have hpow : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by norm_num [zpow_neg]
  rw [hpow]
  by_cases hz : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 = 0
  · have h1 : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 = 0 := by
      have : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 =
          β ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
      rw [this, hz, mul_zero]
    simp [hz, h1]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hz' : (β * x.1 - β * y.1) ^ 2 + (β * x.2 - β * y.2) ^ 2 =
        β ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
    rw [hz']
    field_simp [hβ.ne', hz, hpi]

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    (hd : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc t₀ t₁, f t = f t₀ := by
  have hcont : ContinuousOn f (Set.Icc t₀ t₁) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc t₀ t₁)) :=
    fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ interior (Set.Icc t₀ t₁), deriv f s = 0 :=
    fun s hs => (hd s (interior_subset hs)).deriv
  have hmono : MonotoneOn f (Set.Icc t₀ t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) hcont hdiff fun s hs => by rw [hderiv s hs]
  have hanti : AntitoneOn f (Set.Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hcont hdiff fun s hs => by rw [hderiv s hs]
  intro t ht
  exact le_antisymm (hanti (Set.left_mem_Icc.mpr hle) ht ht.1)
    (hmono (Set.left_mem_Icc.mpr hle) ht ht.1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_02108.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk R J f t hR hf hdf
    have hc : 0 < (k - 2) / R t ^ 2 * f t := by positivity
    rw [hdf]
    constructor
    · constructor
      · intro hpos; nlinarith
      · intro hlt; nlinarith
    · constructor
      · intro hneg; nlinarith
      · intro hlt; nlinarith
  · intro k hk R J f t₀ t₁ hle _ hJ hf
    refine const_of_hasDerivAt_zero hle (fun t ht => ?_)
    have h0 := hf t ht
    rw [hJ t ht, sub_self, mul_zero, zero_mul] at h0
    exact h0
  · intro R J T hT hR hd
    let g : ℝ → ℝ := fun t => R t ^ 2 - (R 0 ^ 2 + 2 * J * t)
    have hgd : ∀ t ∈ Set.Icc 0 T, HasDerivAt g 0 t := fun t ht => by
      have h1 : HasDerivAt (fun s => R s ^ 2) (2 * R t * deriv R t) t := by
        exact ((hR t ht).pow 2).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s => R 0 ^ 2 + 2 * J * s) (2 * J) t := by
        simpa using (hasDerivAt_id t |>.const_mul (2 * J)).const_add (R 0 ^ 2)
      have h3 := h1.sub h2
      have hzero : 2 * R t * deriv R t - 2 * J = 0 := by linarith [hd t ht]
      rwa [hzero] at h3
    intro t ht
    have hconst := const_of_hasDerivAt_zero hT hgd t ht
    dsimp only [g] at hconst
    linarith
  · intro K₁ K₂ J τ κ V xdotn normSqx lnx γ₁ γ₂ I₁ I₂ hK₁ hK₂ _ hjump h1 h2
    have hγ₂ : γ₂ = τ * κ + ((K₂ - K₁) / (K₁ * K₂)) * J * lnx := by linarith
    have hγ₁ : γ₁ = ((K₂ - K₁) / (K₁ * K₂)) * (V - J * (xdotn / normSqx)) := by
      have ha : I₁ + 1 / 2 * γ₁ + I₂ = -V / K₂ + J / K₂ * (xdotn / normSqx) := by linarith [h2]
      have hb : I₁ - 1 / 2 * γ₁ + I₂ = -V / K₁ + J / K₁ * (xdotn / normSqx) := by linarith [h1]
      have hsub : γ₁ = (-V / K₂ + J / K₂ * (xdotn / normSqx)) -
          (-V / K₁ + J / K₁ * (xdotn / normSqx)) := by linarith [ha, hb]
      rw [hsub]; field_simp [hK₁, hK₂]; ring
    have hsum : I₁ + I₂ = -((K₁ + K₂) / (2 * K₁ * K₂)) * (V - J * (xdotn / normSqx)) := by
      have ha : I₁ + 1 / 2 * γ₁ + I₂ = -V / K₂ + J / K₂ * (xdotn / normSqx) := by linarith [h2]
      have hb : I₁ - 1 / 2 * γ₁ + I₂ = -V / K₁ + J / K₁ * (xdotn / normSqx) := by linarith [h1]
      have hadd : I₁ + I₂ = ((-V / K₂ + J / K₂ * (xdotn / normSqx)) +
          (-V / K₁ + J / K₁ * (xdotn / normSqx))) / 2 := by linarith [ha, hb]
      rw [hadd]; field_simp [hK₁, hK₂]; ring
    refine ⟨hγ₂, hγ₁, ?_, ?_⟩
    · rw [hγ₁]
      have hI : (K₂ - K₁) * I₁ - (K₁ - K₂) * I₂ = (K₂ - K₁) * (I₁ + I₂) := by ring
      have : (1 / 2) * (K₁ + K₂) * (((K₂ - K₁) / (K₁ * K₂)) * (V - J * (xdotn / normSqx))) +
          (K₂ - K₁) * (I₁ + I₂) = 0 := by
        rw [hsum]; field_simp [hK₁, hK₂]; ring
      linarith
    · have : (1 / 2) * (K₁ + K₂) * (V - J * (xdotn / normSqx)) + K₁ * K₂ * (I₁ + I₂) = 0 := by
        rw [hsum]; field_simp [hK₁, hK₂]; ring
      linarith
  · intro τ K₁ K₂ γ a b t β hβ hpos hint1 hint2 hzero
    have hM : opM τ (scaleCurve β γ) a b t = β ^ (-2 : ℤ) * opM τ γ a b t := by
      unfold opM
      have hfun : (fun s =>
          τ * curv (scaleCurve β γ) s *
          greenD2 (scaleCurve β γ t) (scaleCurve β γ s)
            (outNormal (scaleCurve β γ) t) (outNormal (scaleCurve β γ) s) *
          speed (scaleCurve β γ) s) =
          fun s => β ^ (-2 : ℤ) *
            (τ * curv γ s * greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) := by
        funext s
        rw [curv_scaleCurve hβ, outNormal_scaleCurve hβ, outNormal_scaleCurve hβ,
          speed_scaleCurve hβ]
        change τ * (β⁻¹ * curv γ s) *
          greenD2 (β * (γ t).1, β * (γ t).2) (β * (γ s).1, β * (γ s).2)
            (outNormal γ t) (outNormal γ s) * (β * speed γ s) = _
        rw [greenD2_scale hβ]
        have hpow : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by norm_num [zpow_neg]
        rw [hpow]; field_simp [hβ.ne']
      rw [hfun, intervalIntegral.integral_const_mul]
    have hG : opG K₁ K₂ (scaleCurve β γ) a b t = β * opG K₁ K₂ γ a b t := by
      unfold opG
      have hterm1 : (1 / 2) * ((K₁ + K₂) / (K₁ * K₂)) *
            (1 - area (scaleCurve β γ) a b / (Real.pi * normSq2 (scaleCurve β γ t))) *
            dot2 (scaleCurve β γ t) (outNormal (scaleCurve β γ) t) =
          β * ((1 / 2) * ((K₁ + K₂) / (K₁ * K₂)) *
            (1 - area γ a b / (Real.pi * normSq2 (γ t))) * dot2 (γ t) (outNormal γ t)) := by
        rw [area_scaleCurve, outNormal_scaleCurve hβ]
        change _ * (1 - β ^ 2 * area γ a b / (Real.pi * normSq2 (β * (γ t).1, β * (γ t).2))) *
          dot2 (β * (γ t).1, β * (γ t).2) (outNormal γ t) = _
        rw [normSq2_scale]
        have hratio : β ^ 2 * area γ a b / (Real.pi * (β ^ 2 * normSq2 (γ t))) =
            area γ a b / (Real.pi * normSq2 (γ t)) := by
          rw [show Real.pi * (β ^ 2 * normSq2 (γ t)) = β ^ 2 * (Real.pi * normSq2 (γ t)) by ring,
            mul_div_mul_left _ _ (pow_ne_zero 2 hβ.ne')]
        rw [hratio]
        unfold dot2; ring
      have hterm2 : (∫ s in a..b,
            (1 - area (scaleCurve β γ) a b / (Real.pi * normSq2 (scaleCurve β γ s))) *
            dot2 (scaleCurve β γ s) (outNormal (scaleCurve β γ) s) *
            greenD1 (scaleCurve β γ t) (scaleCurve β γ s) (outNormal (scaleCurve β γ) t) *
            speed (scaleCurve β γ) s) =
          β * ∫ s in a..b,
            (1 - area γ a b / (Real.pi * normSq2 (γ s))) *
            dot2 (γ s) (outNormal γ s) *
            greenD1 (γ t) (γ s) (outNormal γ t) *
            speed γ s := by
        have hfun : (fun s =>
            (1 - area (scaleCurve β γ) a b / (Real.pi * normSq2 (scaleCurve β γ s))) *
            dot2 (scaleCurve β γ s) (outNormal (scaleCurve β γ) s) *
            greenD1 (scaleCurve β γ t) (scaleCurve β γ s) (outNormal (scaleCurve β γ) t) *
            speed (scaleCurve β γ) s) =
            fun s => β * ((1 - area γ a b / (Real.pi * normSq2 (γ s))) *
              dot2 (γ s) (outNormal γ s) *
              greenD1 (γ t) (γ s) (outNormal γ t) *
              speed γ s) := by
          funext s
          rw [area_scaleCurve, outNormal_scaleCurve hβ, outNormal_scaleCurve hβ,
            speed_scaleCurve hβ]
          change (1 - β ^ 2 * area γ a b / (Real.pi * normSq2 (β * (γ s).1, β * (γ s).2))) *
            dot2 (β * (γ s).1, β * (γ s).2) (outNormal γ s) *
            greenD1 (β * (γ t).1, β * (γ t).2) (β * (γ s).1, β * (γ s).2) (outNormal γ t) *
            (β * speed γ s) = _
          rw [normSq2_scale, greenD1_scale hβ]
          have hratio : β ^ 2 * area γ a b / (Real.pi * (β ^ 2 * normSq2 (γ s))) =
              area γ a b / (Real.pi * normSq2 (γ s)) := by
            rw [show Real.pi * (β ^ 2 * normSq2 (γ s)) = β ^ 2 * (Real.pi * normSq2 (γ s)) by ring,
              mul_div_mul_left _ _ (pow_ne_zero 2 hβ.ne')]
          rw [hratio]
          have hdot : dot2 (β * (γ s).1, β * (γ s).2) (outNormal γ s) =
              β * dot2 (γ s) (outNormal γ s) := by unfold dot2; ring
          rw [hdot]; field_simp [hβ.ne']
        rw [hfun, intervalIntegral.integral_const_mul]
      have hterm3 : (area (scaleCurve β γ) a b / Real.pi) *
            (∫ s in a..b, Real.log (Real.sqrt (normSq2 (scaleCurve β γ s))) *
              greenD2 (scaleCurve β γ t) (scaleCurve β γ s)
                (outNormal (scaleCurve β γ) t) (outNormal (scaleCurve β γ) s) *
              speed (scaleCurve β γ) s) =
          β * ((area γ a b / Real.pi) *
            ∫ s in a..b, Real.log (Real.sqrt (normSq2 (γ s))) *
              greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) := by
        have hcongr : Set.EqOn
            (fun s => Real.log (Real.sqrt (normSq2 (scaleCurve β γ s))) *
              greenD2 (scaleCurve β γ t) (scaleCurve β γ s)
                (outNormal (scaleCurve β γ) t) (outNormal (scaleCurve β γ) s) *
              speed (scaleCurve β γ) s)
            (fun s => β⁻¹ * (Real.log β *
                (greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) +
              Real.log (Real.sqrt (normSq2 (γ s))) *
                greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s))
            (Set.uIcc a b) := by
          intro s hs
          dsimp only
          rw [outNormal_scaleCurve hβ γ t, outNormal_scaleCurve hβ γ s, speed_scaleCurve hβ]
          change Real.log (Real.sqrt (normSq2 (β * (γ s).1, β * (γ s).2))) *
            greenD2 (β * (γ t).1, β * (γ t).2) (β * (γ s).1, β * (γ s).2)
              (outNormal γ t) (outNormal γ s) * (β * speed γ s) = _
          rw [normSq2_scale, Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le,
            Real.log_mul hβ.ne' (Real.sqrt_pos.mpr (hpos s hs)).ne', greenD2_scale hβ]
          have hpow : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by norm_num [zpow_neg]
          rw [hpow]; field_simp [hβ.ne']
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hint1.const_mul (Real.log β)) hint2,
          intervalIntegral.integral_const_mul, hzero, mul_zero, zero_add, area_scaleCurve]
        field_simp [hβ.ne']
      rw [hterm1, hterm2, mul_assoc ((K₂ - K₁) / (K₁ * K₂)) (area (scaleCurve β γ) a b / Real.pi),
        hterm3]
      ring
    refine ⟨hM, hG, fun C hC => ?_⟩
    rw [hM, hG]
    have hpow : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by norm_num [zpow_neg]
    rw [hpow]
    have heq : (β ^ 2)⁻¹ * opM τ γ a b t + C / β ^ 3 * (β * opG K₁ K₂ γ a b t) =
        (β ^ 2)⁻¹ * (opM τ γ a b t + C * opG K₁ K₂ γ a b t) := by
      field_simp [hβ.ne']
    rw [heq, hC, mul_zero]
  · intro R C T hT hR hd
    let g : ℝ → ℝ := fun t => R t ^ 3 - (R 0 ^ 3 + 3 * C * t)
    have hgd : ∀ t ∈ Set.Icc 0 T, HasDerivAt g 0 t := fun t ht => by
      have h1 : HasDerivAt (fun s => R s ^ 3) (3 * R t ^ 2 * deriv R t) t := by
        exact ((hR t ht).pow 3).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun s => R 0 ^ 3 + 3 * C * s) (3 * C) t := by
        simpa using (hasDerivAt_id t |>.const_mul (3 * C)).const_add (R 0 ^ 3)
      have h3 := h1.sub h2
      have hzero : 3 * R t ^ 2 * deriv R t - 3 * C = 0 := by linarith [hd t ht]
      rwa [hzero] at h3
    intro t ht
    have hconst := const_of_hasDerivAt_zero hT hgd t ht
    dsimp only [g] at hconst
    linarith
