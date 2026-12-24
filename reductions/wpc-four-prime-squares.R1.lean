import OMAStatements.S_wpc_four_prime_squares

-- Credit: @LAPRAI

/-!
Reduction of the Waring-Goldbach problem for sums of four squares of primes (every sufficiently
large n = 4 mod 24 is a sum of four squares of primes) into its two 2-adic residue classes modulo
48: n = 4 mod 48 (corresponding to an even number of primes congruent to +-3 mod 8) and
n = 28 mod 48 (corresponding to an odd number of primes congruent to +-3 mod 8).

Unconditional local arithmetic results established before splitting:
1. Exact mod-48 reduction sq_mod48 (n ^ 2 % 48 = (n % 24) ^ 2 % 48) and prime-square congruences
   prime_sq_mod24_of_ge_five (p ^ 2 % 24 = 1 for all primes p >= 5) and prime_sq_mod48_of_ge_five
   (p ^ 2 % 48 = 1 when p = +-1 mod 8 and p ^ 2 % 48 = 25 when p = +-3 mod 8).
2. Four-prime-square local congruence and parity law (four_prime_sq_mod24 and
   four_prime_sq_mod48_parity): any four primes >= 5 have sum of squares = 4 mod 24, landing in
   4 mod 48 or 28 mod 48 according to the parity of how many lie in {3, 5} mod 8.
3. Unconditional exclusion of the even prime 2 and sharp lower bound 52 <= n
   (four_prime_squares_odd_and_ge_52): every representation n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 with
   n % 24 = 4 forces p, q, r, s >= 3 and 52 <= n (attained at 52 = 3^2 + 3^2 + 3^2 + 5^2), ruling
   out n = 4 and n = 28, together with the exact residue split mod24_eq_four_iff_mod48.
-/

namespace OMA.R_wpc_four_prime_squares_R1

private lemma sq_mod48 (n : ℕ) : n ^ 2 % 48 = (n % 24) ^ 2 % 48 := by
  have hdiv : n = 24 * (n / 24) + n % 24 := (Nat.div_add_mod n 24).symm
  conv_lhs => rw [hdiv]
  have hexpand : (24 * (n / 24) + n % 24) ^ 2 =
      48 * (12 * (n / 24) ^ 2 + (n / 24) * (n % 24)) + (n % 24) ^ 2 := by
    ring
  rw [hexpand, Nat.mul_add_mod]

private lemma prime_mod2_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 2 = 1 := by
  by_contra h
  have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h2 | h2 <;> omega

private lemma prime_mod3_ne_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 3 ≠ 0 := by
  intro h
  have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h3 | h3 <;> omega

private lemma prime_sq_mod48_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p ^ 2 % 48 = 1 ↔ p % 8 = 1 ∨ p % 8 = 7) ∧
      (p ^ 2 % 48 = 25 ↔ p % 8 = 3 ∨ p % 8 = 5) := by
  have h2 := prime_mod2_ne_zero hp hp5
  have h3 := prime_mod3_ne_zero hp hp5
  rw [sq_mod48]
  have hr_lt : p % 24 < 24 := Nat.mod_lt p (by decide)
  have hr2 : (p % 24) % 2 = 1 := by omega
  have hr3 : (p % 24) % 3 ≠ 0 := by omega
  have hr8 : p % 8 = (p % 24) % 8 := by omega
  rw [hr8]
  generalize p % 24 = r at hr_lt hr2 hr3
  interval_cases r <;> omega

private lemma prime_sq_mod24_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 2 % 24 = 1 := by
  have h48 := prime_sq_mod48_of_ge_five hp hp5
  have h2 := prime_mod2_ne_zero hp hp5
  have hdich : p ^ 2 % 48 = 1 ∨ p ^ 2 % 48 = 25 := by
    by_cases h17 : p % 8 = 1 ∨ p % 8 = 7
    · exact Or.inl (h48.1.mpr h17)
    · exact Or.inr (h48.2.mpr (by omega))
  omega

private lemma four_prime_sq_mod24 {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hs5 : 5 ≤ s) :
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) % 24 = 4 := by
  have hp1 := prime_sq_mod24_of_ge_five hp hp5
  have hq1 := prime_sq_mod24_of_ge_five hq hq5
  have hr1 := prime_sq_mod24_of_ge_five hr hr5
  have hs1 := prime_sq_mod24_of_ge_five hs hs5
  omega

private lemma four_prime_sq_mod48_dichotomy {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hs5 : 5 ≤ s) :
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) % 48 = 4 ∨
      (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) % 48 = 28 := by
  have h24 := four_prime_sq_mod24 hp hq hr hs hp5 hq5 hr5 hs5
  omega

private lemma prime_sq_mod24_cases {p : ℕ} (hp : p.Prime) :
    (p = 2 ∧ p ^ 2 % 24 = 4) ∨ (p = 3 ∧ p ^ 2 % 24 = 9) ∨ (5 ≤ p ∧ 25 ≤ p ^ 2 ∧ p ^ 2 % 24 = 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hlt : p < 5
  · interval_cases p
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso; exact absurd hp (by decide)
  · have hp5 : 5 ≤ p := by omega
    have hsq : 25 ≤ p ^ 2 := by nlinarith
    exact Or.inr (Or.inr ⟨hp5, hsq, prime_sq_mod24_of_ge_five hp hp5⟩)

private lemma four_prime_squares_odd_and_ge_52 {n p q r s : ℕ}
    (hmod : n % 24 = 4)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hn : n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) :
    3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 3 ≤ s ∧ 52 ≤ n := by
  rcases prime_sq_mod24_cases hp with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ | ⟨hp5, hpsq, hp'⟩ <;>
    rcases prime_sq_mod24_cases hq with ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩ | ⟨hq5, hqsq, hq'⟩ <;>
    rcases prime_sq_mod24_cases hr with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | ⟨hr5, hrsq, hr'⟩ <;>
    rcases prime_sq_mod24_cases hs with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ | ⟨hs5, hssq, hs'⟩ <;>
    omega

private lemma mod24_eq_four_iff_mod48 (n : ℕ) :
    n % 24 = 4 ↔ n % 48 = 4 ∨ n % 48 = 28 := by
  omega

def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 48 = 4 →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 48 = 28 →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_wpc_four_prime_squares.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun n hn hmod24 => ?_⟩
  rcases (mod24_eq_four_iff_mod48 n).mp hmod24 with h4 | h28
  · exact h₁ n (le_trans (le_max_left N₁ N₂) hn) h4
  · exact h₂ n (le_trans (le_max_right N₁ N₂) hn) h28

end OMA.R_wpc_four_prime_squares_R1
