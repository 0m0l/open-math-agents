import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2
import Mathlib
-- Step Erdos100.erdos_100.variants.strong.R2.H2: the collinear case.
-- Credit: @lennyRug
-- Parametrise the line, take an extreme point pm of A. The distances from pm to the points of A are
-- pairwise distinct, hence pairwise at least 1 apart, so their integer parts are distinct naturals
-- bounded by the integer part of the diameter.

namespace OMA.P_e100

theorem line_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset E)
    (hsep : ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
      dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1)
    (hcol : Collinear ℝ (A : Set E)) (hne : A.Nonempty) :
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set E) := by
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p0 ∈ (A : Set E) from hp0)).mp hcol
  have hv' : ∀ p ∈ A, ∃ r : ℝ, p = r • v +ᵥ p0 := fun p hp => hv p (Finset.mem_coe.mpr hp)
  choose! r hr using hv'
  obtain ⟨pm, hpm, hmin⟩ := A.exists_min_image r ⟨p0, hp0⟩
  have hdist : ∀ p ∈ A, dist pm p = (r p - r pm) * ‖v‖ := by
    intro p hp
    have e1 := hr p hp
    have e2 := hr pm hpm
    calc dist pm p = dist (r pm • v +ᵥ p0) (r p • v +ᵥ p0) := by rw [← e1, ← e2]
      _ = (r p - r pm) * ‖v‖ := by
        rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmin p hp))]
  have hinj : Set.InjOn (fun p => dist pm p) (A : Set E) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : dist pm p = dist pm q := hpq
    rw [hdist p hp', hdist q hq'] at hpq'
    by_cases hv0 : v = 0
    · calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [hv0, smul_zero, smul_zero]
        _ = q := (hr q hq').symm
    · have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) hpq'
      have h2 : r p = r q := by linarith
      calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [h2]
        _ = q := (hr q hq').symm
  have hbd : ∀ p ∈ A, dist pm p ≤ Metric.diam (A : Set E) := fun p hp =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hpm)
      (Finset.mem_coe.mpr hp)
  have hinj2 : Set.InjOn (fun p => ⌊dist pm p⌋₊) (A : Set E) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : ⌊dist pm p⌋₊ = ⌊dist pm q⌋₊ := hpq
    apply hinj hp hq
    show dist pm p = dist pm q
    by_contra hneq
    have h1 := hsep pm p pm q hpm hp' hpm hq' hneq
    have h2 := Nat.floor_le (dist_nonneg (x := pm) (y := p))
    have h3 := Nat.floor_le (dist_nonneg (x := pm) (y := q))
    have h4 := Nat.lt_floor_add_one (dist pm p)
    have h5 := Nat.lt_floor_add_one (dist pm q)
    rw [hpq'] at h2 h4
    have h6 : |dist pm p - dist pm q| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : A.card ≤ ⌊Metric.diam (A : Set E)⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn hinj2, ← Finset.card_range (⌊Metric.diam (A : Set E)⌋₊ + 1)]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (hbd p hp))
  have h7 : ((⌊Metric.diam (A : Set E)⌋₊ : ℕ) : ℝ) ≤ Metric.diam (A : Set E) :=
    Nat.floor_le Metric.diam_nonneg
  have h8 : (A.card : ℝ) ≤ (⌊Metric.diam (A : Set E)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

end OMA.P_e100

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R2.H2 := by
  intro n hn A hA hsep hcol
  have h := OMA.P_e100.line_diam A hsep hcol (Finset.card_pos.mp (by omega))
  rw [hA] at h
  exact h
