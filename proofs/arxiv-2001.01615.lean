import OMAStatements.S_arxiv_2001_01615
import Mathlib
open Filter Topology in
theorem hq2aux_2001_g : Tendsto (fun θ : ℝ => (θ - Real.sin θ) / θ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have ha : Tendsto (fun θ : ℝ => |θ|) (𝓝[≠] 0) (𝓝 0) := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ ha
  have h1 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, |θ| ≤ 1 := by
    have : ∀ᶠ θ : ℝ in 𝓝 0, |θ| < 1 := by
      have := (continuous_abs (G := ℝ)).tendsto 0
      simpa using this.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun θ h => h.le
  filter_upwards [h1, self_mem_nhdsWithin] with θ hθ hθ0
  have hne : θ ≠ 0 := hθ0
  have hb := Real.sin_bound hθ
  have hpos : 0 < θ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have ht := abs_nonneg θ
  have h3 : |θ ^ 3| = |θ| ^ 3 := abs_pow θ 3
  have h5 : |θ| ^ 5 ≤ |θ| ^ 3 := pow_le_pow_of_le_one ht hθ (by norm_num)
  have hsq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  have tri : |θ - Real.sin θ| ≤ |Real.sin θ - (θ - θ ^ 3 / 6)| + |θ ^ 3| / 6 := by
    have := abs_add_le (-(Real.sin θ - (θ - θ ^ 3 / 6))) (θ ^ 3 / 6)
    rw [abs_neg, abs_div, show |(6:ℝ)| = 6 by norm_num] at this
    calc |θ - Real.sin θ| = |-(Real.sin θ - (θ - θ ^ 3 / 6)) + θ ^ 3 / 6| := by ring_nf
      _ ≤ _ := this
  rw [hsq]
  nlinarith

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set X := (q - p) ^ 2 + (OMA.S_arxiv_2001_01615.topEdge a ε p) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hsinc : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.continuous_sinc.comp (continuous_id.div_const (2:ℝ))).tendsto 0
    rw [show (1:ℝ) = (Real.sinc ∘ fun x : ℝ => id x / 2) 0 by simp]
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ≠ 0 ∧ 1 / 2 < Real.sinc (θ / 2) := by
    filter_upwards [self_mem_nhdsWithin, hsinc.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))]
      with θ h1 h2
    exact ⟨h1, h2⟩
  have hs_eq : ∀ θ : ℝ, θ ≠ 0 → Real.sin (θ / 2) = θ / 2 * Real.sinc (θ / 2) := by
    intro θ h
    rw [Real.sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
    field_simp
  constructor
  · have hlim : Tendsto (fun θ : ℝ => X / 2 * ((θ - Real.sin θ) / θ ^ 2) / Real.sinc (θ / 2) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := X / 2)).mul hq2aux_2001_g).div (hsinc.pow 2) (by norm_num)
      rw [mul_zero, zero_div] at this
      exact this
    refine hlim.congr' ?_
    filter_upwards [hev] with θ ⟨h1, h2⟩
    have hu : Real.sinc (θ / 2) ≠ 0 := by linarith
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    unfold OMA.S_arxiv_2001_01615.radius
    rw [Real.cot_eq_cos_div_sin, div_pow, Real.sq_sqrt hX0, hsin2, hs_eq θ h1]
    field_simp
    ring
  · have hlim : Tendsto (fun θ : ℝ => Real.sqrt X / Real.sinc (θ / 2)) (𝓝[≠] 0) (𝓝 (Real.sqrt X)) := by
      have := (tendsto_const_nhds (x := Real.sqrt X)).div hsinc (by norm_num)
      rw [div_one] at this
      exact this
    refine hlim.congr' ?_
    filter_upwards [hev] with θ ⟨h1, h2⟩
    have hu : Real.sinc (θ / 2) ≠ 0 := by linarith
    unfold OMA.S_arxiv_2001_01615.radius
    rw [hs_eq θ h1]
    field_simp
    rfl
