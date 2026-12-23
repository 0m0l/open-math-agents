import OMAReductions.R_oeis_a354846_R1_H2_R1

-- Reduction oeis-a354846.R1.H2.R1.H1.R1 of step oeis-a354846.R1.H2.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a354846_R1_H2_R1_H1_R1

open OMA.S_oeis_a354846 OMA.R_oeis_a354846_R1_H2_R1

private lemma six_le_totient {k : ℕ} (hk : 628 < k) : 6 ≤ k.totient := by
  have hpos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  by_cases hbig : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ 7 ≤ p
  · obtain ⟨p, hp, hpk, hp7⟩ := hbig
    have hd : p.totient ∣ k.totient := Nat.totient_dvd_of_dvd hpk
    have hle := Nat.le_of_dvd hpos hd
    rw [Nat.totient_prime hp] at hle
    omega
  · push Not at hbig
    by_cases h16 : 16 ∣ k
    · have hd : Nat.totient 16 ∣ k.totient := Nat.totient_dvd_of_dvd h16
      have hle := Nat.le_of_dvd hpos hd
      have h8 : Nat.totient 16 = 8 := by decide
      omega
    · by_cases h9 : 9 ∣ k
      · have hd : Nat.totient 9 ∣ k.totient := Nat.totient_dvd_of_dvd h9
        have hle := Nat.le_of_dvd hpos hd
        have h6 : Nat.totient 9 = 6 := by decide
        omega
      · by_cases h25 : 25 ∣ k
        · have hd : Nat.totient 25 ∣ k.totient := Nat.totient_dvd_of_dvd h25
          have hle := Nat.le_of_dvd hpos hd
          have h20 : Nat.totient 25 = 20 := by decide
          omega
        · exfalso
          have hle_fac : k.factorization ≤ (120 : ℕ).factorization := by
            intro p
            by_cases hp : p.Prime
            · by_cases hpk : p ∣ k
              · have hp_le5 : p ≤ 5 := by
                  have hlt7 := hbig p hp hpk
                  by_contra hgt
                  have hp6 : p = 6 := by omega
                  rw [hp6] at hp; norm_num at hp
                have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
                  have := hp.two_le
                  interval_cases p <;> norm_num at hp <;> omega
                rcases hcases with rfl | rfl | rfl
                · have hnot : ¬ (2 ^ 4 ∣ k) := h16
                  have hlt : k.factorization 2 < 4 := by
                    by_contra hge
                    exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mpr (by omega))
                  have hf120 : (120 : ℕ).factorization 2 = 3 := by
                    have h120 : (120 : ℕ) = 2 ^ 3 * (3 * 5) := by norm_num
                    rw [h120, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
                        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3),
                        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
                    norm_num
                  omega
                · have hnot : ¬ (3 ^ 2 ∣ k) := h9
                  have hlt : k.factorization 3 < 2 := by
                    by_contra hge
                    exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mpr (by omega))
                  have hf120 : (120 : ℕ).factorization 3 = 1 := by
                    have h120 : (120 : ℕ) = 2 ^ 3 * (3 * 5) := by norm_num
                    rw [h120, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
                        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.Prime.factorization_self (by norm_num : Nat.Prime 3),
                        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 5)]
                    norm_num
                  omega
                · have hnot : ¬ (5 ^ 2 ∣ k) := h25
                  have hlt : k.factorization 5 < 2 := by
                    by_contra hge
                    exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mpr (by omega))
                  have hf120 : (120 : ℕ).factorization 5 = 1 := by
                    have h120 : (120 : ℕ) = 2 ^ 3 * (3 * 5) := by norm_num
                    rw [h120, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
                        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 3),
                        Nat.Prime.factorization_self (by norm_num : Nat.Prime 5)]
                    norm_num
                  omega
              · simp [Nat.factorization_eq_zero_of_not_dvd hpk]
            · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
          have hd120 : k ∣ 120 :=
            (Nat.factorization_le_iff_dvd (by omega) (by norm_num)).mp hle_fac
          have hle120 := Nat.le_of_dvd (by norm_num) hd120
          omega

private lemma two_mul_totient_le {k : ℕ} (_hk : 0 < k) (h2 : 2 ∣ k) :
    2 * k.totient ≤ k := by
  let odds : Finset ℕ := (Finset.range (k / 2)).image (fun i => 2 * i + 1)
  have hsub : (Finset.range k).filter k.Coprime ⊆ odds := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    have hodd : t % 2 = 1 := by
      by_contra hpar
      have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ k.gcd t := Nat.dvd_gcd h2 h2t
      have hc : k.gcd t = 1 := ht.2
      rw [hc] at h2g
      omega
    exact Finset.mem_image.mpr ⟨t / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hle : k.totient ≤ odds.card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have hcard : odds.card ≤ k / 2 := by
    calc odds.card ≤ (Finset.range (k / 2)).card := Finset.card_image_le
      _ = k / 2 := Finset.card_range _
  omega

/-- Prime window for even composites divisible by `4`: `k * (m - 1) < p < k * m` with
`m = k.totient / 2` satisfying `3 ≤ m` and `4 * m ≤ k` (the condition `¬ p ∣ k` is automatic). -/
def H1 : Prop :=
  ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 4 = 0 →
    let m := k.totient / 2
    3 ≤ m → 4 * m ≤ k → ∃ p : ℕ, k * (m - 1) < p ∧ p < k * m ∧ p.Prime

/-- Prime window for even composites with `k % 4 = 2`: writing `j = k / 2`, `j > 314` is odd,
`k.totient = j.totient`, and `m = j.totient / 2` satisfies `3 ≤ m` and `4 * m ≤ k`
(the condition `¬ p ∣ k` is automatic). -/
def H2 : Prop :=
  ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 4 = 2 →
    let j := k / 2
    let m := j.totient / 2
    314 < j → j % 2 = 1 → k.totient = j.totient →
    3 ≤ m → 4 * m ≤ k → ∃ p : ℕ, k * (m - 1) < p ∧ p < k * m ∧ p.Prime

/-- Replace `totativeSum k` by `k * (k.totient / 2)`, prove `6 ≤ k.totient` (hence `p > k`
and `¬ p ∣ k` automatically) and `2 * k.totient ≤ k`, and split on `k mod 4`. -/
theorem main : H1 → H2 → OMA.R_oeis_a354846_R1_H2_R1.H1 := by
  intro h1 h2 k hk hn hev
  have hsum : totativeSum k = k * (k.totient / 2) := sumFormula (by omega)
  have h6 : 6 ≤ k.totient := six_le_totient hk
  have h2t : 2 * k.totient ≤ k := two_mul_totient_le (by omega) (Nat.dvd_of_mod_eq_zero hev)
  have hm3 : 3 ≤ k.totient / 2 := by omega
  have hsub_eq : totativeSum k - k = k * (k.totient / 2 - 1) := by
    rw [hsum]
    have heq : k * (k.totient / 2) = k * (k.totient / 2 - 1) + k := by
      have : k.totient / 2 = (k.totient / 2 - 1) + 1 := by omega
      conv_lhs => rw [this, mul_add, mul_one]
    omega
  have hnot_dvd : ∀ p : ℕ, k * (k.totient / 2 - 1) < p → ¬ p ∣ k := by
    intro p hp hpk
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hge : k * 2 ≤ k * (k.totient / 2 - 1) := Nat.mul_le_mul_left k (by omega)
    omega
  have hmod4 : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hmod4 with h0 | h2m
  · obtain ⟨p, hlo, hhi, hp⟩ := h1 k hk hn h0 hm3 (by omega)
    refine ⟨p, ?_, ?_, hp, hnot_dvd p hlo⟩
    · rwa [hsub_eq]
    · rwa [hsum]
  · have hcop : Nat.Coprime 2 (k / 2) := by
      have : (k / 2) % 2 = 1 := by omega
      exact (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr this)
    have ht_eq : k.totient = (k / 2).totient := by
      have hmul : k = 2 * (k / 2) := by omega
      conv_lhs => rw [hmul]
      rw [Nat.totient_mul hcop]
      have : Nat.totient 2 = 1 := by decide
      rw [this, one_mul]
    obtain ⟨p, hlo, hhi, hp⟩ :=
      h2 k hk hn h2m (by omega) (by omega) ht_eq (by rw [← ht_eq]; exact hm3)
        (by rw [← ht_eq]; omega)
    rw [← ht_eq] at hlo hhi
    refine ⟨p, ?_, ?_, hp, hnot_dvd p hlo⟩
    · rwa [hsub_eq]
    · rwa [hsum]

end OMA.R_oeis_a354846_R1_H2_R1_H1_R1
