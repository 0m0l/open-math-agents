import OMAReductions.R_oeis_a354846_R1_H2_R1

-- Reduction oeis-a354846.R1.H2.R1.H2.R1 of step oeis-a354846.R1.H2.R1.H2
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a354846_R1_H2_R1_H2_R1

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

private lemma three_mul_totient_le {k : ℕ} (h3 : 3 ∣ k) :
    3 * k.totient ≤ 2 * k := by
  let mult3 : Finset ℕ := (Finset.range (k / 3)).image (fun i => 3 * i)
  have hsub1 : (Finset.range k).filter k.Coprime ⊆ Finset.range k := Finset.filter_subset _ _
  have hsub2 : mult3 ⊆ Finset.range k := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hi ⊢
    omega
  have hdisj : Disjoint ((Finset.range k).filter k.Coprime) mult3 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht2
    have hcop : k.Coprime (3 * i) := (Finset.mem_filter.mp ht1).2
    have h3g : 3 ∣ k.gcd (3 * i) := Nat.dvd_gcd h3 ⟨i, rfl⟩
    have hc : k.gcd (3 * i) = 1 := hcop
    rw [hc] at h3g
    omega
  have hcard_u : k.totient + mult3.card ≤ k := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_union_of_disjoint hdisj]
    calc (((Finset.range k).filter k.Coprime) ∪ mult3).card
        ≤ (Finset.range k).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      _ = k := Finset.card_range k
  have hcard_m : mult3.card = k / 3 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

private lemma totient_le_sub_two {k : ℕ} (hk : 1 < k) (hcomp : ¬ k.Prime) :
    k.totient ≤ k - 2 := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hp_lt : p < k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpk) (fun h => hcomp (h ▸ hp))
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range k := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_range]
    rcases ht with rfl | rfl <;> omega
  have hdisj : Disjoint ((Finset.range k).filter k.Coprime) ({0, p} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hc : k.gcd t = 1 := (Finset.mem_filter.mp ht1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
    rcases ht2 with rfl | rfl
    · simp at hc; omega
    · have hpg : t ∣ k.gcd t := Nat.dvd_gcd hpk dvd_rfl
      rw [hc] at hpg
      have := hp.two_le
      have := Nat.le_of_dvd (by norm_num) hpg
      omega
  have hcard_pair : ({0, p} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair (by have := hp.two_le; omega)]
  have hcard_u : k.totient + 2 ≤ k := by
    rw [Nat.totient_eq_card_coprime, ← hcard_pair, ← Finset.card_union_of_disjoint hdisj]
    calc (((Finset.range k).filter k.Coprime) ∪ {0, p}).card
        ≤ (Finset.range k).card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hsub)
      _ = k := Finset.card_range k
  omega

/-- Prime window for odd composites divisible by `3`: `k * (m - 1) < p < k * m` with
`m = k.totient / 2` satisfying `3 ≤ m` and `3 * m ≤ k` (the condition `¬ p ∣ k` is automatic). -/
def H1 : Prop :=
  ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 2 = 1 → 3 ∣ k →
    let m := k.totient / 2
    3 ≤ m → 3 * m ≤ k → ∃ p : ℕ, k * (m - 1) < p ∧ p < k * m ∧ p.Prime

/-- Prime window for odd composites coprime to `3`: `k * (m - 1) < p < k * m` with
`m = k.totient / 2` satisfying `3 ≤ m` and `2 * m ≤ k - 2` (the condition `¬ p ∣ k` is automatic). -/
def H2 : Prop :=
  ∀ k : ℕ, 628 < k → ¬ k.Prime → k % 2 = 1 → ¬ 3 ∣ k →
    let m := k.totient / 2
    3 ≤ m → 2 * m ≤ k - 2 → ∃ p : ℕ, k * (m - 1) < p ∧ p < k * m ∧ p.Prime

/-- Replace `totativeSum k` by `k * (k.totient / 2)`, prove `6 ≤ k.totient` (hence `p > k`
and `¬ p ∣ k` automatically), bound `k.totient` by `2k/3` or `k-2`, and split on `3 ∣ k`. -/
theorem main : H1 → H2 → OMA.R_oeis_a354846_R1_H2_R1.H2 := by
  intro h1 h2 k hk hn hodd
  have hsum : totativeSum k = k * (k.totient / 2) := sumFormula (by omega)
  have h6 : 6 ≤ k.totient := six_le_totient hk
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
  by_cases h3 : 3 ∣ k
  · have h3t := three_mul_totient_le h3
    obtain ⟨p, hlo, hhi, hp⟩ := h1 k hk hn hodd h3 hm3 (by omega)
    refine ⟨p, ?_, ?_, hp, hnot_dvd p hlo⟩
    · rwa [hsub_eq]
    · rwa [hsum]
  · have hsub := totient_le_sub_two (by omega) hn
    obtain ⟨p, hlo, hhi, hp⟩ := h2 k hk hn hodd h3 hm3 (by omega)
    refine ⟨p, ?_, ?_, hp, hnot_dvd p hlo⟩
    · rwa [hsub_eq]
    · rwa [hsum]

end OMA.R_oeis_a354846_R1_H2_R1_H2_R1
