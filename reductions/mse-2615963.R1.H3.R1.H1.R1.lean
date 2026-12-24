import OMAReductions.R_mse_2615963_R1_H3_R1

/-!
# Witness of a proper `3 (mod 4)` prime factor and `3`-divisibility split

Reduction of `OMA.R_mse_2615963_R1_H3_R1.H1`:
1. Proves unconditionally that every odd composite `n ≡ 3 (mod 4)` has a proper prime factor
   `q < n` with `q ≡ 3 (mod 4)` (otherwise all prime factors are `≡ 1 (mod 4)`, forcing
   `n ≡ 1 (mod 4)`).
2. Splits the remaining obligation into `H1` (`3 ∣ n`) and `H2` (`¬ 3 ∣ n`), carrying the
   guaranteed proper `3 (mod 4)` prime factor witness.
-/

namespace OMA.R_mse_2615963_R1_H3_R1_H1_R1

open Finset Polynomial

private noncomputable def S (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (Chebyshev.C ℤ ((n : ℤ) - 1)).eval (k : ℤ)

private lemma exists_prime_three_mod_four {n : ℕ} (hodd : Odd n) (hmod : n % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    have hpodd : Odd p := hodd.of_dvd_nat hpd
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hpodd with ⟨t, ht⟩
      omega
    rcases hp4 with hp1 | hp3
    · obtain ⟨m, hm⟩ := hpd
      have hm_lt : m < n := by
        have := hp.two_le
        have hm0 : 0 < m := by
          by_contra hz
          have : m = 0 := by omega
          subst this; omega
        nlinarith
      have hmodd : Odd m := hodd.of_dvd_nat ⟨p, by rw [hm, mul_comm]⟩
      have hm4 : m % 4 = 3 := by
        rw [hm, Nat.mul_mod, hp1] at hmod
        omega
      obtain ⟨q, hq, hqm, hq4⟩ := ih m hm_lt hmodd hm4
      exact ⟨q, hq, dvd_trans hqm ⟨p, by rw [hm, mul_comm]⟩, hq4⟩
    · exact ⟨p, hp, hpd, hp3⟩

/-- Case `3 ∣ n` for odd squarefree composite `n ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → ¬ n.Prime → n % 4 = 3 → 3 ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r < n ∧ r % 4 = 3) →
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ Int.ModEq (q : ℤ) (S n) (-1)

/-- Case `¬ 3 ∣ n` for odd squarefree composite `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → ¬ n.Prime → n % 4 = 3 → ¬ 3 ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r < n ∧ r % 4 = 3) →
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ Int.ModEq (q : ℤ) (S n) (-1)

theorem main : H1 → H2 → OMA.R_mse_2615963_R1_H3_R1.H1 := by
  intro h1 h2 n ho hsq hnp hmod
  obtain ⟨r, hr, hrd, hr4⟩ := exists_prime_three_mod_four ho hmod
  have hle : r ≤ n := Nat.le_of_dvd (by omega) hrd
  have hlt : r < n := lt_of_le_of_ne hle (fun heq => hnp (heq ▸ hr))
  have hw : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r < n ∧ r % 4 = 3 := ⟨r, hr, hrd, hlt, hr4⟩
  by_cases h3 : 3 ∣ n
  · exact h1 n ho hsq hnp hmod h3 hw
  · exact h2 n ho hsq hnp hmod h3 hw

end OMA.R_mse_2615963_R1_H3_R1_H1_R1
