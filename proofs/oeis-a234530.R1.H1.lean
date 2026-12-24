import OMAReductions.R_oeis_a234530_R1

-- Step oeis-a234530.R1.H1: hypothesis H1 of reduction oeis-a234530.R1
-- Credit: @DomTheDeveloper
-- Euler's pentagonal number theorem mod 2: q(n) is odd only at pentagonal n,
-- and the only prime pentagonal numbers are 2, 5 and 7.

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace OMA.P_oeis_a234530_R1_H1

theorem distincts_mod_two :
    PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ZMod 2)) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) (by norm_num)
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have two : (2 : (ZMod 2)⟦X⟧) = 0 := by
    have h0 : (2 : ZMod 2) = 0 := rfl
    calc (2 : (ZMod 2)⟦X⟧) = C (2 : ZMod 2) := (map_ofNat C 2).symm
      _ = 0 := by rw [h0, map_zero]
  have hf : (fun i : ℕ => ∑ j ∈ range 2, (X : (ZMod 2)⟦X⟧) ^ ((i + 1) * j)) =
      fun i => 1 - X ^ (i + 1) := by
    funext i
    simp only [sum_range_succ, sum_range_zero, mul_zero, pow_zero, mul_one, zero_add]
    linear_combination (X : (ZMod 2)⟦X⟧) ^ (i + 1) * two
  rw [hf] at h1
  have := h1.unique h2
  simpa [Nat.Partition.countRestricted_two] using this

theorem not_pentagonal (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : p ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  have h := two_mul_natCast_pentagonal k
  rw [hk] at h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ k * (3 * k - 1) := ⟨2, by linarith⟩
  have hp8 : (8 : ℤ) ≤ p := by exact_mod_cast h7
  rcases hpz.dvd_or_dvd hdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have h2 : 2 = t * (3 * (p * t) - 1) := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp0; linarith
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hb : (p : ℤ) * t ≤ -8 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t - 1) (by linarith : (0:ℤ) ≤ -(3 * (p * t) - 1) - 25)]
    · simp at h2
    · have hb : 8 ≤ (p : ℤ) * t := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ t - 1) (by linarith : (0:ℤ) ≤ (3 * (p * t) - 1) - 23)]
  · have h2 : 2 = k * t := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hp0; rw [ht] at h; linarith
    have hk2 : k ∣ 2 := ⟨t, h2⟩
    have hb : k.natAbs ∣ 2 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hk2
    have hle : k.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) hb
    have : -2 ≤ k ∧ k ≤ 2 := by omega
    obtain ⟨hl, hu⟩ := this
    interval_cases k <;> omega

end OMA.P_oeis_a234530_R1_H1

open OMA.P_oeis_a234530_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a234530_R1.H1 := by
  show ∀ p : ℕ, p.Prime → 7 < p → Even (OMA.S_oeis_a234530.q p)
  intro p hp h7
  have h := congrArg (PowerSeries.coeff p) distincts_mod_two
  rw [coeff_mk, PowerSeries.coeff_pentagonalSeries_eq_zero _ (not_pentagonal p hp h7)] at h
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  exact h
