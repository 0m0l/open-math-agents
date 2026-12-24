import OMAStatements.S_arxiv_1803_10224

open Filter Asymptotics
open scoped Topology

noncomputable def OMA.hsq (z : ℂ) : ℂ := z ^ (((2:ℕ):ℂ)⁻¹)

lemma OMA.hsq_sq (z : ℂ) : OMA.hsq z ^ (2:ℕ) = z := Complex.cpow_nat_inv_pow z (by norm_num)

lemma OMA.hsq_cont {f : ℂ → ℂ} (hf : ContinuousAt f 0) (h1 : f 0 = 1) :
    ContinuousAt (fun q => OMA.hsq (f q)) 0 := by
  unfold OMA.hsq
  have : (1:ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  rw [← h1] at this
  exact (continuousAt_cpow_const this).comp hf

lemma OMA.alg (a D u q : ℂ) (hD : D = 1 + q * a) (hD0 : D ≠ 0) (hE : 1 + u ≠ 0)
    (h : u ^ 2 * D = D - q) :
    (1 - u) / 2 - q / 4 = q ^ 2 * ((-2 * a / D + 1 / (D * (1 + u))) / (4 * (1 + u))) := by
  field_simp
  subst hD
  linear_combination (-4 * u - 2 * q - 4) * h

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  set D : ℂ → ℂ := fun q => 1 + q * A q with hDdef
  have hDc : ContinuousAt D 0 := continuousAt_const.add (continuousAt_id.mul hA)
  have hD0 : D 0 = 1 := by simp [D]
  set w : ℂ → ℂ := fun q => q / D q with hwdef
  have hwc : ContinuousAt w 0 := continuousAt_id.div hDc (by rw [hD0]; norm_num)
  have hw0 : w 0 = 0 := by simp [w]
  set u : ℂ → ℂ := fun q => OMA.hsq (1 - w q) with hudef
  have huc : ContinuousAt u 0 :=
    OMA.hsq_cont (continuousAt_const.sub hwc) (by simp [hw0])
  have hu0 : u 0 = 1 := by simp [u, hw0, OMA.hsq]
  have hu2 : ∀ q, u q ^ 2 = 1 - w q := fun q => OMA.hsq_sq _
  -- eventual facts
  have hDne : ∀ᶠ q in 𝓝[≠] (0:ℂ), D q ≠ 0 := by
    have := hDc.eventually_ne (show D 0 ≠ 0 by rw [hD0]; norm_num)
    exact nhdsWithin_le_nhds this
  have huclose : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖u q - 1‖ < 1/2 := by
    have : Tendsto (fun q => u q - 1) (𝓝 0) (𝓝 0) := by
      have := huc.tendsto.sub_const 1; rwa [hu0, sub_self] at this
    have h2 : ∀ᶠ q in 𝓝 (0:ℂ), u q - 1 ∈ Metric.ball (0:ℂ) (1/2) :=
      this (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2))
    exact nhdsWithin_le_nhds (h2.mono fun q hq => by simpa using hq)
  have hqne : ∀ᶠ q in 𝓝[≠] (0:ℂ), q ≠ 0 := self_mem_nhdsWithin
  have hE : ∀ q, ‖u q - 1‖ < 1/2 → 1 + u q ≠ 0 := by
    intro q hq h
    have : u q - 1 = -2 := by linear_combination h
    rw [this] at hq; norm_num at hq
  have hjform : ∀ᶠ q in 𝓝[≠] (0:ℂ), j q = d * D q / q ∧ j q ≠ 0 := by
    filter_upwards [hj, hqne, hDne] with q h1 h2 h3
    refine ⟨?_, ?_⟩
    · rw [h1]; simp only [hDdef]; field_simp
    · rw [h1]
      have : q⁻¹ + A q = (1 + q * A q) / q := by field_simp
      rw [this]; exact mul_ne_zero hd (div_ne_zero h3 h2)
  set s : ℂ → ℂ := fun q => OMA.hsq (j q)
  set r : ℂ → ℂ := fun q => s q * u q
  set x : ℂ → ℂ := fun q => (1 - u q) / 2
  have hjw : ∀ᶠ q in 𝓝[≠] (0:ℂ), j q * (1 - w q) = j q - d := by
    filter_upwards [hjform, hqne, hDne] with q h1 h2 h3
    rw [h1.1]; simp only [w]; field_simp
  refine ⟨x, r, s, ?_, ?_, ?_⟩
  · -- big O
    set g : ℂ → ℂ := fun q => (-2 * A q / D q + 1 / (D q * (1 + u q))) / (4 * (1 + u q))
    have hgc : ContinuousAt g 0 := by
      have hE0 : (1 + u 0) ≠ 0 := by rw [hu0]; norm_num
      have hD0' : D 0 ≠ 0 := by rw [hD0]; norm_num
      apply ContinuousAt.div
      · apply ContinuousAt.add
        · exact (continuousAt_const.mul hA).div hDc hD0'
        · exact continuousAt_const.div (hDc.mul (continuousAt_const.add huc)) (mul_ne_zero hD0' hE0)
      · exact continuousAt_const.mul (continuousAt_const.add huc)
      · exact mul_ne_zero (by norm_num) hE0
    have hgO : g =O[𝓝[≠] (0:ℂ)] (fun _ => (1:ℂ)) :=
      (hgc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
    have : (fun q => q ^ (2:ℕ) * g q) =O[𝓝[≠] (0:ℂ)] (fun q => q ^ (2:ℕ)) := by
      simpa using (isBigO_refl (fun q : ℂ => q ^ (2:ℕ)) _).mul hgO
    refine this.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [hDne, huclose] with q h3 h4
    have h5 := hE q h4
    have h6 := hu2 q
    simp only [g, x]
    refine (OMA.alg (A q) (D q) (u q) q rfl h3 h5 ?_).symm
    rw [h6]; simp only [hwdef]; field_simp
  · filter_upwards [hjform, hjw, huclose] with q h1 h2 h4
    have h5 := hE q h4
    have hs2 : s q ^ 2 = j q := OMA.hsq_sq _
    have hs : s q ≠ 0 := by intro h; rw [h] at hs2; exact h1.2 (by rw [← hs2]; ring)
    refine ⟨?_, hs2, ?_, ?_, ?_⟩
    · simp only [r]; rw [mul_pow, hs2, hu2, h2]
    · simp only [x]; intro h; apply h5; linear_combination -2 * h
    · simp only [r]; intro h; apply h5
      have : s q * (1 + u q) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs
      · exact h
    · simp only [x, r]
      have : (1 - u q) / 2 - 1 = -(1 + u q) / 2 := by ring
      rw [this, div_eq_div_iff (by
          intro h; apply h5; linear_combination -2 * h) (by
          intro h; apply h5
          have : s q * (1 + u q) = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left hs)]
      ring
  · intro y r' s' hy H
    have hyc : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖y q‖ < 1/4 := by
      have : ∀ᶠ q in 𝓝[≠] (0:ℂ), y q ∈ Metric.ball (0:ℂ) (1/4) :=
        hy (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4))
      exact this.mono fun q hq => by simpa using hq
    filter_upwards [H, hjform, hjw, huclose, hyc] with q h h1 h2 h4 h7
    obtain ⟨hr2, hs2, hy1, hrs, heq⟩ := h
    have hs : s' q ≠ 0 := by intro h; rw [h] at hs2; exact h1.2 (by rw [← hs2]; ring)
    have key : 2 * y q * s' q = s' q - r' q := by
      field_simp at heq; linear_combination heq
    set v := 1 - 2 * y q
    have hrv : r' q = v * s' q := by simp only [v]; linear_combination key
    have hv2 : v ^ 2 = u q ^ 2 := by
      rw [hu2]
      have : v ^ 2 * j q = (1 - w q) * j q := by
        linear_combination (-v ^ 2) * hs2 - (r' q + v * s' q) * hrv + hr2 - h2
      exact mul_right_cancel₀ h1.2 this
    have hsum : v + u q ≠ 0 := by
      intro hh
      have e : v + u q - 2 = (-2 * y q) + (u q - 1) := by simp only [v]; ring
      have : ‖v + u q - 2‖ < 1 := by
        rw [e]; calc ‖-2 * y q + (u q - 1)‖ ≤ ‖-2 * y q‖ + ‖u q - 1‖ := norm_add_le _ _
          _ < 1 := by rw [norm_mul]; norm_num; linarith
      rw [hh] at this; norm_num at this
    have : v = u q := by
      have : (v - u q) * (v + u q) = 0 := by linear_combination hv2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsum)
    simp only [x]; rw [← this]; simp only [v]; ring
