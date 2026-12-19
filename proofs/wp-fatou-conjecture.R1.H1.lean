import OMAReductions.R_wp_fatou_conjecture_R1

open OMA.S_wp_fatou_conjecture OMA.R_wp_fatou_conjecture_R1
open Filter Topology Bornology

private lemma continuous_quadIter (p : ℕ) :
    Continuous (fun q : ℂ × ℂ => (quadMap q.1)^[p] q.2) := by
  induction p with
  | zero => exact continuous_snd
  | succ p ih =>
    have hfun : (fun q : ℂ × ℂ => (quadMap q.1)^[p + 1] q.2) =
        (fun q : ℂ × ℂ => ((quadMap q.1)^[p] q.2) ^ 2 + q.1) := by
      ext q
      rw [Function.iterate_succ_apply']
      rfl
    rw [hfun]
    exact (ih.pow 2).add continuous_fst

private lemma continuous_quadIter_param (p : ℕ) (z : ℂ) :
    Continuous (fun c : ℂ => (quadMap c)^[p] z) :=
  (continuous_quadIter p).comp (continuous_id.prodMk continuous_const)

private lemma continuous_quadIter_point (p : ℕ) (c : ℂ) :
    Continuous (fun z : ℂ => (quadMap c)^[p] z) :=
  (continuous_quadIter p).comp (continuous_const.prodMk continuous_id)

private noncomputable def quadIterDeriv : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | p + 1, c, z => 2 * (quadMap c)^[p] z * quadIterDeriv p c z

private lemma hasDerivAt_quadIter (p : ℕ) (c z : ℂ) :
    HasDerivAt (fun w => (quadMap c)^[p] w) (quadIterDeriv p c z) z := by
  induction p with
  | zero =>
    exact hasDerivAt_id z
  | succ p ih =>
    have hfun : (fun w => (quadMap c)^[p + 1] w) =
        (fun w => ((quadMap c)^[p] w) ^ 2 + c) := by
      ext w
      rw [Function.iterate_succ_apply']
      rfl
    rw [hfun]
    have h1 := (ih.pow 2).add_const c
    simpa [quadIterDeriv, pow_one, mul_assoc] using h1

private lemma deriv_quadIter (p : ℕ) (c z : ℂ) :
    deriv (quadMap c)^[p] z = quadIterDeriv p c z :=
  (hasDerivAt_quadIter p c z).deriv

private lemma continuous_quadIterDeriv (p : ℕ) :
    Continuous (fun q : ℂ × ℂ => quadIterDeriv p q.1 q.2) := by
  induction p with
  | zero => exact continuous_const
  | succ p ih =>
    exact (continuous_const.mul (continuous_quadIter p)).mul ih

private lemma quadMap_escape_step {c w : ℂ} (h3 : 3 ≤ ‖w‖) (hc : ‖c‖ + 1 ≤ ‖w‖) :
    2 * ‖w‖ ≤ ‖quadMap c w‖ := by
  have htri : ‖w ^ 2‖ - ‖c‖ ≤ ‖w ^ 2 + c‖ := by
    have h := norm_add_le (w ^ 2 + c) (-c)
    have hsub : w ^ 2 + c + -c = w ^ 2 := by ring
    rw [hsub, norm_neg] at h
    linarith
  have hsq : ‖w ^ 2‖ = ‖w‖ * ‖w‖ := by rw [norm_pow, sq]
  have h3w : 3 * ‖w‖ ≤ ‖w‖ * ‖w‖ := by nlinarith
  dsimp [quadMap]
  linarith

private lemma quadIter_escape_pow {c w : ℂ} (h3 : 3 ≤ ‖w‖) (hc : ‖c‖ + 1 ≤ ‖w‖) :
    ∀ m : ℕ, (2 : ℝ) ^ m * ‖w‖ ≤ ‖(quadMap c)^[m] w‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hwm : ‖w‖ ≤ ‖(quadMap c)^[m] w‖ := by nlinarith
    have hstep := quadMap_escape_step (c := c) (w := (quadMap c)^[m] w)
      (by linarith) (by linarith)
    rw [Function.iterate_succ_apply']
    rw [pow_succ']
    linarith

private lemma tendsto_cobounded_of_escape {c : ℂ} {k₀ : ℕ}
    (h3 : 3 ≤ ‖(quadMap c)^[k₀] 0‖) (hc : ‖c‖ + 1 ≤ ‖(quadMap c)^[k₀] 0‖) :
    Tendsto (fun k => (quadMap c)^[k] 0) atTop (cobounded ℂ) := by
  rw [tendsto_def]
  intro s hs
  have hbd : IsBounded sᶜ := isBounded_compl_iff.mpr hs
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hbd
  have h2top : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop.mp h2top (max R 0 + 1)).exists_forall_of_atTop
  refine Filter.eventually_atTop.mpr ⟨k₀ + M, fun k hk => ?_⟩
  have hk_eq : k = (k - k₀) + k₀ := by omega
  have hnorm : (2 : ℝ) ^ (k - k₀) * ‖(quadMap c)^[k₀] 0‖ ≤ ‖(quadMap c)^[k] 0‖ := by
    conv_rhs => rw [hk_eq, Function.iterate_add_apply]
    exact quadIter_escape_pow h3 hc (k - k₀)
  have h2ge : max R 0 + 1 ≤ (2 : ℝ) ^ (k - k₀) := hM (k - k₀) (by omega)
  have hgt : R < ‖(quadMap c)^[k] 0‖ := by
    have hRle : R ≤ max R 0 := le_max_left R 0
    have h0le : 0 ≤ max R 0 := le_max_right R 0
    nlinarith
  by_contra hnot
  have hmem : (quadMap c)^[k] 0 ∈ Metric.closedBall (0 : ℂ) R := hR hnot
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

private lemma isHyperbolic_escaping_nhds {c : ℂ}
    (hesc : Tendsto (fun k => (quadMap c)^[k] 0) atTop (cobounded ℂ)) :
    ∀ᶠ c' in 𝓝 c, IsHyperbolicParam c' := by
  let B : ℝ := max 4 (‖c‖ + 3)
  have hcompl : (Metric.closedBall (0 : ℂ) B)ᶜ ∈ cobounded ℂ :=
    isBounded_compl_iff.mp (by simpa using Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B))
  have hev := hesc.eventually hcompl
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hgt : B < ‖(quadMap c)^[k₀] 0‖ := by
    by_contra hle
    push Not at hle
    exact hk₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
  have hcont : Continuous (fun c' : ℂ => ‖(quadMap c')^[k₀] 0‖) :=
    (continuous_quadIter_param k₀ 0).norm
  have hopen1 : IsOpen {c' : ℂ | max 4 (‖c‖ + 2) < ‖(quadMap c')^[k₀] 0‖} :=
    isOpen_lt continuous_const hcont
  have hmem1 : c ∈ {c' : ℂ | max 4 (‖c‖ + 2) < ‖(quadMap c')^[k₀] 0‖} := by
    change max 4 (‖c‖ + 2) < ‖(quadMap c)^[k₀] 0‖
    have hle : max 4 (‖c‖ + 2) ≤ B := max_le_max_left 4 (by linarith)
    linarith
  have hnhds1 : ∀ᶠ c' in 𝓝 c, max 4 (‖c‖ + 2) < ‖(quadMap c')^[k₀] 0‖ :=
    hopen1.mem_nhds hmem1
  have hnhds2 : ∀ᶠ c' in 𝓝 c, c' ∈ Metric.ball c 1 :=
    Metric.ball_mem_nhds c one_pos
  filter_upwards [hnhds1, hnhds2] with c' h1 h2
  left
  have hc'norm : ‖c'‖ < ‖c‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at h2
    have htri := norm_sub_norm_le c' c
    linarith
  have h3 : 3 ≤ ‖(quadMap c')^[k₀] 0‖ := by
    have : (4 : ℝ) ≤ max 4 (‖c‖ + 2) := le_max_left _ _
    linarith
  have hc' : ‖c'‖ + 1 ≤ ‖(quadMap c')^[k₀] 0‖ := by
    have : ‖c‖ + 2 ≤ max 4 (‖c‖ + 2) := le_max_right _ _
    linarith
  exact tendsto_cobounded_of_escape h3 hc'

private lemma isHyperbolic_attracting_nhds {c : ℂ} {p : ℕ} {z : ℂ} {j : ℕ}
    (hcyc : IsAttractingCycle (quadMap c) p z)
    (horb : Tendsto (fun k => (quadMap c)^[j + p * k] 0) atTop (𝓝 z)) :
    ∀ᶠ c' in 𝓝 c, IsHyperbolicParam c' := by
  rcases hcyc with ⟨hp, hfix, _, hmult⟩
  rw [deriv_quadIter] at hmult
  let q : ℝ := (‖quadIterDeriv p c z‖ + 1) / 2
  have hq_nonneg : 0 ≤ q := by
    have : 0 ≤ ‖quadIterDeriv p c z‖ := norm_nonneg _
    dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hderiv_lt_q : ‖quadIterDeriv p c z‖ < q := by dsimp [q]; linarith
  -- 1. Uniform contraction neighborhood in (c', w)
  have hcontD : ContinuousAt (fun x : ℂ × ℂ => ‖quadIterDeriv p x.1 x.2‖) (c, z) :=
    ((continuous_quadIterDeriv p).norm).continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcontD (q - ‖quadIterDeriv p c z‖)
    (by linarith)
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hD_le : ∀ c' ∈ Metric.ball c r, ∀ w ∈ Metric.closedBall z r,
      ‖quadIterDeriv p c' w‖ ≤ q := by
    intro c' hc' w hw
    have hdist : dist (c', w) (c, z) < ρ := by
      rw [Prod.dist_eq]
      rw [Metric.mem_ball] at hc'
      rw [Metric.mem_closedBall] at hw
      exact max_lt (lt_of_lt_of_le hc' (by dsimp [r]; linarith))
        (lt_of_le_of_lt hw (by dsimp [r]; linarith))
    have h := hρ hdist
    rw [Real.dist_eq] at h
    have h2 := (abs_lt.mp h).2
    linarith
  -- 2. Continuity of c' ↦ (quadMap c')^[p] z at c
  have hcontF : ContinuousAt (fun c' : ℂ => (quadMap c')^[p] z) c :=
    (continuous_quadIter_param p z).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcontF ((1 - q) * r)
    (mul_pos (by linarith) hr_pos)
  -- 3. Critical orbit enters Metric.ball z r
  obtain ⟨k₀, hk₀⟩ := (horb.eventually (Metric.ball_mem_nhds z hr_pos)).exists
  have hcontOrb : ContinuousAt (fun c' : ℂ => (quadMap c')^[j + p * k₀] 0) c :=
    (continuous_quadIter_param (j + p * k₀) 0).continuousAt
  have hnhdsOrb : ∀ᶠ c' in 𝓝 c, (quadMap c')^[j + p * k₀] 0 ∈ Metric.ball z r :=
    hcontOrb.eventually (Metric.isOpen_ball.mem_nhds hk₀)
  have hnhds1 : ∀ᶠ c' in 𝓝 c, c' ∈ Metric.ball c r := Metric.ball_mem_nhds c hr_pos
  have hnhds2 : ∀ᶠ c' in 𝓝 c, c' ∈ Metric.ball c δ₂ := Metric.ball_mem_nhds c hδ₂_pos
  filter_upwards [hnhds1, hnhds2, hnhdsOrb] with c' hc'1 hc'2 horb'
  right
  let F : ℂ → ℂ := (quadMap c')^[p]
  have hF_lip : ∀ w₁ ∈ Metric.closedBall z r, ∀ w₂ ∈ Metric.closedBall z r,
      ‖F w₁ - F w₂‖ ≤ q * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hdiff : ∀ w ∈ Metric.closedBall z r, DifferentiableAt ℂ F w :=
      fun w _ => (hasDerivAt_quadIter p c' w).differentiableAt
    have hbound : ∀ w ∈ Metric.closedBall z r, ‖deriv F w‖ ≤ q := by
      intro w hw
      rw [deriv_quadIter]
      exact hD_le c' hc'1 w hw
    simpa [F] using (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound hw₂ hw₁
  have hFz_dist : ‖F z - z‖ ≤ (1 - q) * r := by
    have h := hδ₂ (Metric.mem_ball.mp hc'2)
    rw [hfix, dist_eq_norm] at h
    exact le_of_lt h
  have hF_maps : ∀ w ∈ Metric.closedBall z r, F w ∈ Metric.closedBall z r := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have hlip := hF_lip w (by rwa [Metric.mem_closedBall, dist_eq_norm]) z
      (Metric.mem_closedBall_self hr_pos.le)
    have htri : ‖F w - z‖ ≤ ‖F w - F z‖ + ‖F z - z‖ := by
      have : F w - z = (F w - F z) + (F z - z) := by ring
      rw [this]
      exact norm_add_le _ _
    nlinarith
  -- Construct fixed point z' as limit of u m = F^[m] z
  let u : ℕ → ℂ := fun m => F^[m] z
  have hu_mem : ∀ m : ℕ, u m ∈ Metric.closedBall z r := by
    intro m
    induction m with
    | zero => exact Metric.mem_closedBall_self hr_pos.le
    | succ m ih =>
      change F^[m + 1] z ∈ Metric.closedBall z r
      rw [Function.iterate_succ_apply']
      exact hF_maps _ ih
  have hu_step : ∀ m : ℕ, dist (u m) (u (m + 1)) ≤ dist (u 0) (u 1) * q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : u (m + 1) = F (u m) := Function.iterate_succ_apply' F m z
      have h2 : u (m + 2) = F (u (m + 1)) := Function.iterate_succ_apply' F (m + 1) z
      rw [h1, h2]
      have hlip := hF_lip (u m) (hu_mem m) (u (m + 1)) (hu_mem (m + 1))
      rw [← dist_eq_norm, ← dist_eq_norm] at hlip
      calc dist (F (u m)) (F (u (m + 1)))
          ≤ q * dist (u m) (u (m + 1)) := hlip
        _ ≤ q * (dist (u 0) (u 1) * q ^ m) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = dist (u 0) (u 1) * q ^ (m + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric q (dist (u 0) (u 1)) hq_lt1 hu_step
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz'_mem : z' ∈ Metric.closedBall z r :=
    Metric.isClosed_closedBall.mem_of_tendsto hz' (Filter.Eventually.of_forall hu_mem)
  have hz'_fix : F z' = z' := by
    have h1 : Tendsto (fun m => F (u m)) atTop (𝓝 (F z')) :=
      ((continuous_quadIter_point p c').continuousAt).tendsto.comp hz'
    have h2 : Tendsto (fun m => u (m + 1)) atTop (𝓝 z') :=
      hz'.comp (tendsto_add_atTop_nat 1)
    have heq : (fun m => F (u m)) = (fun m => u (m + 1)) := by
      ext m; exact (Function.iterate_succ_apply' F m z).symm
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨p, z', ⟨hp, hz'_fix, (hasDerivAt_quadIter p c' z').differentiableAt, ?_⟩,
    j + p * k₀, ?_⟩
  · rw [deriv_quadIter]
    exact lt_of_le_of_lt (hD_le c' hc'1 z' hz'_mem) hq_lt1
  · let w₀ : ℂ := (quadMap c')^[j + p * k₀] 0
    have hw₀_mem : w₀ ∈ Metric.closedBall z r := Metric.ball_subset_closedBall horb'
    have hiter_mem : ∀ m : ℕ, F^[m] w₀ ∈ Metric.closedBall z r := by
      intro m
      induction m with
      | zero => exact hw₀_mem
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hF_maps _ ih
    have hiter_dist : ∀ m : ℕ, ‖F^[m] w₀ - z'‖ ≤ q ^ m * ‖w₀ - z'‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hlip := hF_lip (F^[m] w₀) (hiter_mem m) z' hz'_mem
        calc ‖F (F^[m] w₀) - z'‖
            = ‖F (F^[m] w₀) - F z'‖ := by rw [hz'_fix]
          _ ≤ q * ‖F^[m] w₀ - z'‖ := hlip
          _ ≤ q * (q ^ m * ‖w₀ - z'‖) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (m + 1) * ‖w₀ - z'‖ := by rw [pow_succ']; ring
    have htend0 : Tendsto (fun m : ℕ => q ^ m * ‖w₀ - z'‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).mul_const ‖w₀ - z'‖
    have htendF : Tendsto (fun m : ℕ => F^[m] w₀) atTop (𝓝 z') := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun m => norm_nonneg _) hiter_dist htend0
    have heq_orb : (fun m : ℕ => (quadMap c')^[j + p * k₀ + p * m] 0) =
        (fun m : ℕ => F^[m] w₀) := by
      ext m
      dsimp [F, w₀]
      rw [← Function.iterate_mul, add_comm (j + p * k₀), Function.iterate_add_apply]
    rw [heq_orb]
    exact htendF

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R1.H1 := by
  unfold OMA.R_wp_fatou_conjecture_R1.H1
  rw [Metric.isOpen_iff]
  intro c hc
  have hnhds : ∀ᶠ c' in 𝓝 c, IsHyperbolicParam c' := by
    rcases hc with hesc | ⟨p, z, hcyc, j, horb⟩
    · exact isHyperbolic_escaping_nhds hesc
    · exact isHyperbolic_attracting_nhds hcyc horb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  exact ⟨ε, hε, hball⟩
