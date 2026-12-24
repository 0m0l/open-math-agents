import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1
import Mathlib

/-!
# ABC.abc.variants.quality.R1.H2.R1.H1.R1.H1: integer exponents give every real exponent

Given `ε > 0`, take `m ≥ 1` with `1/m ≤ ε` and put `s = r^(1/m)` for the radical `r ≥ 1`, so
`s ≤ r^ε` and `s^m = r`. Then `r * s < c` gives `r^(m+1) < c^m`, and `rc^2 * s < c` gives
`rc^(2m) * r < c^m`; the real set lies inside the integer set of that `m`, which is finite.
-/

namespace ABCQualityStep

lemma radical_pos (n : ℕ) : 0 < ABC.radical n := by
  unfold ABC.radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

end ABCQualityStep

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ)⁻¹ ≤ ε := by
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
    have hmpos : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
    refine ⟨m0 + 1, by omega, ?_⟩
    rw [inv_le_comm₀ hmpos hε]
    rw [one_div] at hm0
    push_cast
    linarith
  obtain ⟨K, hK⟩ := h m hm
  refine ⟨K, hK.subset ?_⟩
  intro ⟨a, b, c⟩ hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨ha, hb, hc, hpw, hsum, hsq1, hsq2, hr1, hK', hr2, hp⟩ := hx
  have r1 : (1 : ℝ) ≤ (ABC.radical (a * b * c) : ℝ) := by
    exact_mod_cast ABCQualityStep.radical_pos _
  have r0 : (0 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by linarith
  set r : ℝ := (ABC.radical (a * b * c) : ℝ) with hr
  set s := r ^ ((m : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsm : s ^ m = r := Real.rpow_inv_natCast_pow r0.le (by omega)
  have hse : s ≤ r ^ ε := Real.rpow_le_rpow_of_exponent_le r1 hmε
  have hrε : r ^ (1 + ε) = r * r ^ ε := by rw [Real.rpow_add r0, Real.rpow_one]
  refine ⟨ha, hb, hc, hpw, hsum, hsq1, hsq2, ?_, hK', ?_, hp⟩
  · have h1 : r * s < (c : ℝ) := by
      calc r * s ≤ r * r ^ ε := by gcongr
        _ = r ^ (1 + ε) := hrε.symm
        _ < c := hr1
    have h2 : (r * s) ^ m < (c : ℝ) ^ m := pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have h3 : (r * s) ^ m = r ^ (m + 1) := by rw [mul_pow, hsm, ← pow_succ]
    rw [h3, hr] at h2
    exact_mod_cast h2
  · have h1 : (ABC.radical c : ℝ) ^ 2 * s < (c : ℝ) := by
      calc (ABC.radical c : ℝ) ^ 2 * s ≤ (ABC.radical c : ℝ) ^ 2 * r ^ ε := by gcongr
        _ < (c : ℝ) := hr2
    have h2 : ((ABC.radical c : ℝ) ^ 2 * s) ^ m < (c : ℝ) ^ m :=
      pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have h3 : ((ABC.radical c : ℝ) ^ 2 * s) ^ m = (ABC.radical c : ℝ) ^ (2 * m) * r := by
      rw [mul_pow, hsm, ← pow_mul]
    rw [h3, hr] at h2
    exact_mod_cast h2
