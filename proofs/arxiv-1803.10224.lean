import OMAStatements.S_arxiv_1803_10224
import Mathlib

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  have hq0 : Tendsto (fun q : ℂ => q) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
  have hAt : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  set w : ℂ → ℂ := fun q => 1 + q * A q with hw_def
  have hw : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℂ))).add (hq0.mul hAt)
    simpa using this
  have hw0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), w q ≠ 0 := hw.eventually_ne one_ne_zero
  set u : ℂ → ℂ := fun q => q / w q with hu_def
  have hu : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have := hq0.div hw one_ne_zero
    rw [zero_div] at this
    exact this
  -- the relation d = j * u and j ≠ 0
  have hju : ∀ᶠ q in 𝓝[≠] (0 : ℂ), j q * u q = d ∧ j q ≠ 0 := by
    filter_upwards [hj, hne, hw0] with q hjq hq hwq
    have hjq' : j q = d * w q / q := by
      rw [hjq, hw_def]; field_simp
    refine ⟨?_, ?_⟩
    · rw [hjq', hu_def]; field_simp
    · rw [hjq']; exact div_ne_zero (mul_ne_zero hd hwq) hq
  set ρ : ℂ → ℂ := fun q => (1 - u q) ^ (2 : ℂ)⁻¹ with hρ_def
  have hρsq : ∀ q, ρ q ^ 2 = 1 - u q := fun q => Complex.cpow_ofNat_inv_pow _ 2
  have hρ : Tendsto ρ (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h1 : Tendsto (fun q => 1 - u q) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℂ))).sub hu
      simpa using this
    have h2 := ((continuousAt_cpow_const (b := (2 : ℂ)⁻¹)
      (Complex.one_mem_slitPlane)).tendsto).comp h1
    simpa [Function.comp_def] using h2
  set s : ℂ → ℂ := fun q => j q ^ (2 : ℂ)⁻¹ with hs_def
  have hssq : ∀ q, s q ^ 2 = j q := fun q => Complex.cpow_ofNat_inv_pow _ 2
  set x : ℂ → ℂ := fun q => (1 - ρ q) / 2 with hx_def
  have hρ1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ρ q + 1 ≠ 0 := by
    have := hρ.add_const 1
    norm_num at this
    exact this.eventually_ne (by norm_num)
  have hρball : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖ρ q - 1‖ < 1 / 2 := by
    have := hρ.sub_const 1
    simp only [sub_self] at this
    have h := this.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h] with q hq
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hx0 : Tendsto x (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℂ))).sub hρ).div_const 2
    simpa [hx_def] using this
  refine ⟨x, fun q => s q * ρ q, s, ?_, ?_, ?_⟩
  · -- the expansion
    have hid : ∀ q, x q - q / 4 = x q ^ 2 + (u q - q) / 4 := by
      intro q
      have := hρsq q
      simp only [hx_def]
      linear_combination (-1 / 4 : ℂ) * this
    have hwinv : (fun q => (w q)⁻¹) =O[𝓝[≠] (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      (hw.inv₀ one_ne_zero).isBigO_one ℂ
    have huO : u =O[𝓝[≠] (0 : ℂ)] (fun q => q) := by
      have := (isBigO_refl (fun q : ℂ => q) (𝓝[≠] (0 : ℂ))).mul hwinv
      simpa [hu_def, div_eq_mul_inv] using this
    have hxO : x =O[𝓝[≠] (0 : ℂ)] (fun q => q) := by
      have h1x : Tendsto (fun q => (4 * (1 - x q))⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (4 * (1 - 0))⁻¹) :=
        ((tendsto_const_nhds.sub hx0).const_mul 4).inv₀ (by norm_num)
      have hb := h1x.isBigO_one ℂ
      refine IsBigO.congr' (huO.mul hb) ?_ (Eventually.of_forall fun q => by simp)
      · filter_upwards [h1x.eventually_ne (by norm_num : (4 * (1 - (0 : ℂ)))⁻¹ ≠ 0)] with q hq
        have h4 : 4 * (1 - x q) ≠ 0 := by
          intro h; apply hq; rw [h, inv_zero]
        have := hρsq q
        have hu' : u q = 1 - ρ q ^ 2 := by rw [this]; ring
        simp only [hx_def] at h4 ⊢
        have h5 : ρ q + 1 ≠ 0 := by intro h; apply h4; linear_combination 2 * h
        rw [hu', show 4 * (1 - (1 - ρ q) / 2) = 2 * (ρ q + 1) by ring]
        field_simp
        ring
    have hx2 : (fun q => x q ^ 2) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) := hxO.pow 2
    have huq : (fun q => u q - q) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ 2) := by
      have hb : Tendsto (fun q => -(A q) / w q) (𝓝[≠] (0 : ℂ)) (𝓝 (-(A 0) / 1)) :=
        hAt.neg.div hw one_ne_zero
      have := (isBigO_refl (fun q : ℂ => q ^ 2) (𝓝[≠] (0 : ℂ))).mul (hb.isBigO_one ℂ)
      refine (this.congr' ?_ (Eventually.of_forall fun q => by simp))
      filter_upwards [hw0] with q hwq
      simp only [hu_def, hw_def] at hwq ⊢
      field_simp
      ring
    have hsum := hx2.add (huq.const_mul_left (1 / 4 : ℂ))
    refine hsum.congr' (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => rfl)
    show x q ^ 2 + 1 / 4 * (u q - q) = x q - q / 4
    rw [hid q]; ring
  · filter_upwards [hju, hρ1] with q hq hq1
    obtain ⟨hjuq, hjq⟩ := hq
    have hsq : s q ≠ 0 := by
      intro h0; apply hjq; rw [← hssq q, h0]; ring
    refine ⟨?_, hssq q, ?_, ?_, ?_⟩
    · rw [mul_pow, hssq, hρsq]
      linear_combination (-1 : ℂ) * hjuq
    · simp only [hx_def]
      intro h
      apply hq1
      linear_combination (-2 : ℂ) * h
    · have : s q * ρ q + s q = s q * (ρ q + 1) := by ring
      rw [this]
      exact mul_ne_zero hsq hq1
    · have h2 : (1 - ρ q) / 2 - 1 ≠ 0 := by
        intro h; apply hq1; linear_combination (-2 : ℂ) * h
      have h3 : s q * ρ q + s q ≠ 0 := by
        have : s q * ρ q + s q = s q * (ρ q + 1) := by ring
        rw [this]; exact mul_ne_zero hsq hq1
      simp only [hx_def]
      rw [div_eq_div_iff h2 h3]
      ring
  · intro y r' s' hy hev
    have hyball : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖y q‖ < 1 / 4 := by
      have h := hy.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [h] with q hq
      simpa [Metric.mem_ball, dist_zero_right] using hq
    filter_upwards [hev, hju, hyball, hρball] with q hq hjq hyq hρq
    obtain ⟨hr, hs, hy1, hrs, heq⟩ := hq
    obtain ⟨hjuq, hj0⟩ := hjq
    have hs0 : s' q ≠ 0 := by
      intro h0; apply hj0; rw [← hs, h0]; ring
    -- 2 y s' = s' - r'
    have hys : 2 * y q * s' q = s' q - r' q := by
      rw [div_eq_div_iff hy1 hrs] at heq
      linear_combination heq
    -- (r'/s')^2 = ρ^2
    have hsq : (r' q - s' q * ρ q) * (r' q + s' q * ρ q) = 0 := by
      have : r' q ^ 2 = s' q ^ 2 * ρ q ^ 2 := by
        rw [hr, hs, hρsq]; linear_combination hjuq
      linear_combination this
    rcases mul_eq_zero.1 hsq with h | h
    · -- r' = s' ρ
      simp only [hx_def]
      have : 2 * y q * s' q = s' q * (1 - ρ q) := by rw [hys]; linear_combination (-1 : ℂ) * h
      have h2 : 2 * y q = 1 - ρ q := mul_right_cancel₀ hs0 (by rw [this]; ring)
      linear_combination h2 / 2
    · exfalso
      have : 2 * y q * s' q = s' q * (1 + ρ q) := by rw [hys]; linear_combination (-1 : ℂ) * h
      have h2 : 2 * y q = 1 + ρ q := mul_right_cancel₀ hs0 (by rw [this]; ring)
      have e1 : ρ q - 1 = 2 * y q - 2 := by linear_combination -h2
      rw [e1] at hρq
      have : ‖(2 : ℂ)‖ ≤ ‖2 * y q‖ + ‖2 * y q - 2‖ := by
        have := norm_sub_le (2 * y q) (2 * y q - 2)
        simpa using this
      rw [norm_mul] at this
      norm_num at this
      linarith
