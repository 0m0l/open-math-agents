import FormalConjectures.Wikipedia.Bloch

-- Reduction Bloch.landauConstant_exact_value.R3 of Bloch and Landau constants — landauConstant exact value
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- This split keeps the known Rademacher upper bound as H1, separates the geometric transfer
-- for maps omitting two values as H2, and leaves the normalized locally univalent case as H3.

namespace OMA.R_Bloch_landauConstant_exact_value_R3

open Metric Set

private theorem disk_of_single_omission {s : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hmiss : ¬ ∃ x y, x ∉ s ∧ y ∉ s ∧ x ≠ y) : ∃ c, ball c r ⊆ s := by
  classical
  by_cases hex : ∃ x, x ∉ s
  · obtain ⟨x, hx⟩ := hex
    refine ⟨x + (r : ℂ), ?_⟩
    intro y hy
    by_contra hyn
    have he : x = y := by
      by_contra hne
      exact hmiss ⟨x, y, hx, hyn, hne⟩
    rw [← he, mem_ball_iff_norm, show x - (x + (r : ℂ)) = -(r : ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hy
    exact (lt_irrefl _ hy)
  · exact ⟨0, fun y _ => by by_contra hy; exact hex ⟨y, hy⟩⟩

private theorem transfer_disk {g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg' : ∀ z ∈ ball 0 1, deriv g z ≠ 0)
    (hnorm : 1 ≤ ‖deriv g 0‖)
    (hcover : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 →
      deriv F 0 = 1 → (∀ z ∈ ball 0 1, deriv F z ≠ 0) →
      ∃ c, ball c r ⊆ F '' ball 0 1) :
    ∃ c, ball c r ⊆ g '' ball 0 1 := by
  let d := deriv g 0
  have hdpos : 0 < ‖d‖ := zero_lt_one.trans_le hnorm
  have hd : d ≠ 0 := norm_pos_iff.mp hdpos
  let F : ℂ → ℂ := fun z => (g z - g 0) / d
  have hF (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt F (deriv g z / d) z :=
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).sub_const (g 0)).div_const d
  have hF0 : deriv F 0 = 1 := by
    rw [(hF 0 (mem_ball_self zero_lt_one)).deriv]
    exact div_self hd
  obtain ⟨c, hc⟩ := hcover F
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (by simp [F]) hF0
    (fun z hz => by rw [(hF z hz).deriv]; exact div_ne_zero (hg' z hz) hd)
  let b := d * c + g 0
  refine ⟨b, ?_⟩
  intro w hw
  have hmem : (w - g 0) / d ∈ ball c r := by
    rw [mem_ball_iff_norm] at hw ⊢
    have he : (w - g 0) / d - c = (w - b) / d := by
      dsimp [b]
      field_simp
      ring
    rw [he, norm_div, div_lt_iff₀ hdpos]
    exact hw.trans_le (le_mul_of_one_le_right hr hnorm)
  obtain ⟨z, hz, he⟩ := hc hmem
  exact ⟨z, hz, sub_left_inj.mp ((div_left_inj' hd).mp (by simpa [F] using he))⟩

/-- H1: Rademacher's known upper bound. -/
def H1 : Prop :=
  Bloch.landauConstant ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- H2: transfer from maps omitting two values to normalized locally univalent maps. -/
def H2 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    (∃ x y, x ∉ f '' ball 0 1 ∧ y ∉ f '' ball 0 1 ∧ x ≠ y) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball 0 1, deriv g z ≠ 0) ∧ 1 ≤ ‖deriv g 0‖ ∧
      g '' ball 0 1 ⊆ f '' ball 0 1

/-- H3: the remaining covering estimate for normalized locally univalent maps. -/
def H3 : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 →
    (∀ z ∈ ball 0 1, deriv g z ≠ 0) →
    ∃ c, ball c (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)) ⊆
      g '' ball 0 1

theorem main : H1 → H2 → H3 → type_of% @Bloch.landauConstant_exact_value := by
  intro h1 h2 h3
  apply le_antisymm h1
  unfold Bloch.landauConstant
  apply le_csSup
  · refine ⟨1, ?_⟩
    intro r hr
    obtain ⟨c, hc⟩ := hr id differentiableOn_id (by simp)
    rw [image_id] at hc
    by_cases hp : 0 < r
    · exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hp hc
    · linarith
  intro f hf hf0
  have hr : (0 : ℝ) ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) := by
    positivity
  by_cases hmiss : ∃ x y, x ∉ f '' ball 0 1 ∧ y ∉ f '' ball 0 1 ∧ x ≠ y
  · obtain ⟨g, hg, hcrit, hnorm, hsub⟩ := h2 f hf hf0 hmiss
    obtain ⟨c, hc⟩ := transfer_disk hr hg hcrit hnorm h3
    exact ⟨c, hc.trans hsub⟩
  · exact disk_of_single_omission hr hmiss

end OMA.R_Bloch_landauConstant_exact_value_R3
