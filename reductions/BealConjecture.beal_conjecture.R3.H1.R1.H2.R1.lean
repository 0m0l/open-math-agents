import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1
import Mathlib

/-!
Beal's Conjecture (Distinct Normalized Exponents): Mod-16 Obstructions for `r = 4`
and Exponent-Structure Decomposition of `BealConjecture.beal_conjecture.R3.H1.R1.H2`.

Proves five unconditional mod-16 and 4-divisibility invariants when `r = 4`:
1. `Even c → i = 4 → b % 16 = 15`
2. `Even c → j = 4 → a % 16 = 15`
3. `Even a → i ≠ 3 → Odd j → b % 16 = 1`
4. `Even b → Odd i → a % 16 = 1`
5. `j = 4 → Even a → 4 ∣ a`

and splits `R3.H1.R1.H2` into three mathematically distinct walls:
* `H1`: Right-hand fourth-power branch (`r = 4`), enriched with all five mod-16 / `4 ∣ a`
  invariants.
* `H2`: Left-hand fourth-power branch (`r` an odd prime and `(i, j) = (3, 4)` or `i = 4` with
  `j` an odd prime at least `5`).
* `H3`: Pure odd-prime distinct-exponent core (`i < j` and `r` all odd primes).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1

/-- Right-hand fourth-power branch (`a ^ i + b ^ j = c ^ 4`, `i < j` in `{4} ∪ {odd primes}`),
enriched with pairwise coprimality, base bounds, exact parity, mod-8 invariants, and all five
unconditional mod-16 and 4-divisibility obstructions. -/
def H1 : Prop :=
  ∀ a b c i j : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧ (Odd i → Odd j → 8 ∣ a + b)) →
    ((Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1)) →
    (Even c → i = 4 → b % 16 = 15) →
    (Even c → j = 4 → a % 16 = 15) →
    (Even a → i ≠ 3 → Odd j → b % 16 = 1) →
    (Even b → Odd i → a % 16 = 1) →
    (j = 4 → Even a → 4 ∣ a) →
    a ^ i + b ^ j ≠ c ^ 4

/-- Left-hand fourth-power branch (`a ^ i + b ^ j = c ^ r` with `r` an odd prime and either
`(i, j) = (3, 4)` or `i = 4` with `j` an odd prime at least `5`), retaining full pairwise
coprimality, base bounds, exact parity, and mod-8 obstructions when `Even c`. -/
def H2 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j.Prime ∧ Odd j ∧ 5 ≤ j)) →
    (r.Prime ∧ Odd r) →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7)) →
    a ^ i + b ^ j ≠ c ^ r

/-- Pure odd-prime distinct-exponent core (`a ^ i + b ^ j = c ^ r` with odd primes `i < j`
and odd prime `r`), retaining full pairwise coprimality, base bounds, exact parity, and
`Even c → 8 ∣ a + b`. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j) → (r.Prime ∧ Odd r) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    a ^ i + b ^ j ≠ c ^ r

section

private theorem exp_ge_three {k : ℕ} (hk : k = 4 ∨ (k.Prime ∧ Odd k)) : 3 ≤ k := by
  rcases hk with rfl | ⟨hp, hodd⟩
  · omega
  · have h2 : 2 ≤ k := hp.two_le
    obtain ⟨m, hm⟩ := hodd
    omega

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨m, hm⟩ := ho
  omega

private theorem even_pow_mod_sixteen {x k : ℕ} (hx : Even x) (hk : 4 ≤ k) :
    x ^ k % 16 = 0 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  have h16 : 16 ∣ x ^ 4 := ⟨m ^ 4, by rw [hm]; ring⟩
  have hdiv : 16 ∣ x ^ k := by
    rw [ht, pow_add]
    exact dvd_mul_of_dvd_left h16 (x ^ t)
  obtain ⟨q, hq⟩ := hdiv
  omega

private theorem odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨m, hm⟩ := hx
  by_cases hm2 : m % 2 = 0
  · have hq : x = 4 * (m / 2) + 1 := by omega
    have h8 : x ^ 2 = 8 * (2 * (m / 2) ^ 2 + (m / 2)) + 1 := by rw [hq]; ring
    omega
  · have hq : x = 4 * (m / 2) + 3 := by omega
    have h8 : x ^ 2 = 8 * (2 * (m / 2) ^ 2 + 3 * (m / 2) + 1) + 1 := by rw [hq]; ring
    omega

private theorem odd_pow_four_mod_sixteen {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h2 : x ^ 2 % 8 = 1 := odd_sq_mod_eight hx
  obtain ⟨q, hq⟩ : ∃ q, x ^ 2 = 8 * q + 1 := ⟨x ^ 2 / 8, by omega⟩
  have h16 : x ^ 4 = 16 * (4 * q ^ 2 + q) + 1 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (8 * q + 1) ^ 2 := by rw [hq]
      _ = 16 * (4 * q ^ 2 + q) + 1 := by ring
  omega

private theorem sq_mod_sixteen_of_mod_eight {x : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) :
    x ^ 2 % 16 = 1 := by
  rcases hx with h1 | h7
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 1 := ⟨x / 8, by omega⟩
    have h16 : x ^ 2 = 16 * (4 * q ^ 2 + q) + 1 := by rw [hq]; ring
    omega
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 7 := ⟨x / 8, by omega⟩
    have h16 : x ^ 2 = 16 * (4 * q ^ 2 + 7 * q + 3) + 1 := by rw [hq]; ring
    omega

private theorem pow_odd_mod_sixteen_of_mod_eight {x k : ℕ}
    (hx : x % 8 = 1 ∨ x % 8 = 7) (hk : Odd k) : x ^ k % 16 = x % 16 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : x ^ 2 % 16 = 1 := sq_mod_sixteen_of_mod_eight hx
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep : x ^ (2 * (m + 1) + 1) = x ^ (2 * m + 1) * x ^ 2 := by
      rw [← pow_add]
      congr 1
    rw [hstep, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem four_dvd_of_even_and_cube_mod_sixteen {a : ℕ}
    (heva : Even a) (hcube : a ^ 3 % 16 = 0) : 4 ∣ a := by
  obtain ⟨m, hm⟩ := heva
  by_cases hm2 : m % 2 = 0
  · exact ⟨m / 2, by omega⟩
  · exfalso
    have haq : a = 4 * (m / 2) + 2 := by omega
    have h16 : a ^ 3 = 16 * (4 * (m / 2) ^ 3 + 6 * (m / 2) ^ 2 + 3 * (m / 2)) + 8 := by
      rw [haq]
      ring
    omega

end

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 h3 a b c i j r ha hb hc hab hi hj hr hij hcop hsz hexp hpar hmodc hmodr heq
  have hi3 : 3 ≤ i := exp_ge_three hi
  have hj3 : 3 ≤ j := exp_ge_three hj
  rcases hr with rfl | hrodd
  · have hmodr4 : (Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1) := hmodr rfl
    have hc16_i4 : Even c → i = 4 → b % 16 = 15 := by
      intro hevc hi4
      have hoddab : Odd a ∧ Odd b := by
        rcases hpar with ⟨_, _, hoddc⟩ | ⟨_, _, hoddc⟩ | ⟨hodda, hoddb, _⟩
        · exact False.elim (not_even_and_odd hevc hoddc)
        · exact False.elim (not_even_and_odd hevc hoddc)
        · exact ⟨hodda, hoddb⟩
      obtain ⟨hodda, _⟩ := hoddab
      have hjodd : Odd j := by
        rcases hj with hj4 | ⟨_, hjodd⟩
        · omega
        · exact hjodd
      have hb8 : b % 8 = 7 := (hmodc hevc).1 hi4
      have ha16 : a ^ i % 16 = 1 := by
        rw [hi4]
        exact odd_pow_four_mod_sixteen hodda
      have hb16 : b ^ j % 16 = b % 16 := pow_odd_mod_sixteen_of_mod_eight (Or.inr hb8) hjodd
      have hc16 : c ^ 4 % 16 = 0 := even_pow_mod_sixteen hevc (by omega)
      have h := congrArg (fun x : ℕ => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, hc16] at h
      omega
    have hc16_j4 : Even c → j = 4 → a % 16 = 15 := by
      intro hevc hj4
      have hoddab : Odd a ∧ Odd b := by
        rcases hpar with ⟨_, _, hoddc⟩ | ⟨_, _, hoddc⟩ | ⟨hodda, hoddb, _⟩
        · exact False.elim (not_even_and_odd hevc hoddc)
        · exact False.elim (not_even_and_odd hevc hoddc)
        · exact ⟨hodda, hoddb⟩
      obtain ⟨_, hoddb⟩ := hoddab
      have hiodd : Odd i := by
        rcases hi with hi4 | ⟨_, hiodd⟩
        · omega
        · exact hiodd
      have ha8 : a % 8 = 7 := (hmodc hevc).2.1 hj4
      have ha16 : a ^ i % 16 = a % 16 := pow_odd_mod_sixteen_of_mod_eight (Or.inr ha8) hiodd
      have hb16 : b ^ j % 16 = 1 := by
        rw [hj4]
        exact odd_pow_four_mod_sixteen hoddb
      have hc16 : c ^ 4 % 16 = 0 := even_pow_mod_sixteen hevc (by omega)
      have h := congrArg (fun x : ℕ => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, hc16] at h
      omega
    have ha16_b1 : Even a → i ≠ 3 → Odd j → b % 16 = 1 := by
      intro heva hi_ne3 hjodd
      have hoddc : Odd c := by
        rcases hpar with ⟨_, _, hoddc⟩ | ⟨hodda, _, _⟩ | ⟨hodda, _, _⟩
        · exact hoddc
        · exact False.elim (not_even_and_odd heva hodda)
        · exact False.elim (not_even_and_odd heva hodda)
      have hb8 : b % 8 = 1 := hmodr4.1 heva hjodd
      have ha16 : a ^ i % 16 = 0 := even_pow_mod_sixteen heva (by omega)
      have hb16 : b ^ j % 16 = b % 16 := pow_odd_mod_sixteen_of_mod_eight (Or.inl hb8) hjodd
      have hc16 : c ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hoddc
      have h := congrArg (fun x : ℕ => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, hc16] at h
      omega
    have hb16_a1 : Even b → Odd i → a % 16 = 1 := by
      intro hevb hiodd
      have hoddc : Odd c := by
        rcases hpar with ⟨_, hoddb, _⟩ | ⟨_, _, hoddc⟩ | ⟨_, hoddb, _⟩
        · exact False.elim (not_even_and_odd hevb hoddb)
        · exact hoddc
        · exact False.elim (not_even_and_odd hevb hoddb)
      have ha8 : a % 8 = 1 := hmodr4.2 hevb hiodd
      have ha16 : a ^ i % 16 = a % 16 := pow_odd_mod_sixteen_of_mod_eight (Or.inl ha8) hiodd
      have hb16 : b ^ j % 16 = 0 := even_pow_mod_sixteen hevb (by omega)
      have hc16 : c ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hoddc
      have h := congrArg (fun x : ℕ => x % 16) heq
      rw [Nat.add_mod, ha16, hb16, hc16] at h
      omega
    have h4a : j = 4 → Even a → 4 ∣ a := by
      intro hj4 heva
      have hi_eq3 : i = 3 := hexp.1 hj4
      have hoddbc : Odd b ∧ Odd c := by
        rcases hpar with ⟨_, hoddb, hoddc⟩ | ⟨hodda, _, _⟩ | ⟨hodda, _, _⟩
        · exact ⟨hoddb, hoddc⟩
        · exact False.elim (not_even_and_odd heva hodda)
        · exact False.elim (not_even_and_odd heva hodda)
      obtain ⟨hoddb, hoddc⟩ := hoddbc
      have hb16 : b ^ j % 16 = 1 := by
        rw [hj4]
        exact odd_pow_four_mod_sixteen hoddb
      have hc16 : c ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hoddc
      have h := congrArg (fun x : ℕ => x % 16) heq
      rw [hi_eq3, Nat.add_mod, hb16, hc16] at h
      have hcube : a ^ 3 % 16 = 0 := by omega
      exact four_dvd_of_even_and_cube_mod_sixteen heva hcube
    exact h1 a b c i j ha hb hc hab hi hj hij hcop hsz hexp hpar hmodc hmodr4
      hc16_i4 hc16_j4 ha16_b1 hb16_a1 h4a heq
  · rcases hi with rfl | hiodd
    · obtain ⟨hjp, hj5⟩ := hexp.2 rfl
      have hjodd : Odd j := by
        rcases hj with hj4 | ⟨_, hjodd⟩
        · omega
        · exact hjodd
      exact h2 a b c 4 j r ha hb hc hab (Or.inr ⟨rfl, hjp, hjodd, hj5⟩) hrodd
        hcop hsz hpar (fun hevc => ⟨(hmodc hevc).1, (hmodc hevc).2.1⟩) heq
    · rcases hj with rfl | hjodd
      · have hi_eq3 : i = 3 := hexp.1 rfl
        exact h2 a b c i 4 r ha hb hc hab (Or.inl ⟨hi_eq3, rfl⟩) hrodd
          hcop hsz hpar (fun hevc => ⟨(hmodc hevc).1, (hmodc hevc).2.1⟩) heq
      · exact h3 a b c i j r ha hb hc hab hiodd hjodd hrodd hij
          hcop hsz hpar (fun hevc => (hmodc hevc).2.2 hiodd.2 hjodd.2) heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
