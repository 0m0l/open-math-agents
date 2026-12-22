import OMAStatements.S_mo_468368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hA : A = 0 := Subsingleton.elim _ _
    subst hA
    constructor
    · intro h
      exfalso
      simp at h

    · rintro ⟨n, hn, h⟩
      simp [zero_pow hn.ne'] at h
  have hfin : spectralRadius ℂ A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) A)
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hle : ENNReal.ofReal ‖A‖ ≤ spectralRadius ℂ A := by
      apply ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      apply ENNReal.ofReal_le_ofReal
      have h1 := hc n hn
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn
      calc ‖A‖ = (‖A‖ ^ n) ^ (1 / (n : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]
        _ ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    linarith
  · rintro ⟨n, hn, h⟩
    obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
    have hr : (spectralRadius ℂ A).toReal = ‖z‖ := by
      rw [← hzr]; simp
    have hzn : z ^ n ∈ spectrum ℂ (A ^ n) := spectrum.pow_image_subset A n ⟨z, hz, rfl⟩
    have h1 : ‖z‖ ^ n ≤ ‖A ^ n‖ := by
      rw [← norm_pow]; exact spectrum.norm_le_norm_of_mem hzn
    have h2 : ‖z‖ ^ n < ‖A‖ ^ n := lt_of_le_of_lt h1 h
    have h3 : ‖z‖ < ‖A‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg _) h2
    rw [hr]; linarith
