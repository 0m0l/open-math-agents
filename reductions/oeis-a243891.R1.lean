import OMAStatements.S_oeis_a243891
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Reduction oeis-a243891.R1 of A243891: primes of the form f(n) = 2*n^2 + 62*n + 29 other than 4253
-- are not Mersenne prime exponents.
-- Credit: @vmancier
-- Eliminates n = 1 (mod 3) (3 | f n) and n = 2 (mod 7) (7 | f n), proves a verified binary
-- modular exponentiation helper powMod to eliminate n = 3 (1399 | M_233), n = 11 (343081 | M_953),
-- n = 20 (326903 | M_2069), and n = 21 (53113 | M_2213), and splits the remaining range into
-- H1 (n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a243891_R1

open OMA.S_oeis_a243891

/-- Remaining cases 1 <= n <= 100 not eliminated by mod 3, mod 7, or explicit Mersenne factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → n % 3 ≠ 1 → n % 7 ≠ 2 →
    n ≠ 3 → n ≠ 11 → n ≠ 20 → n ≠ 21 →
    (f n).Prime → f n ≠ 4253 → ¬ (2 ^ f n - 1).Prime

/-- Remaining cases n > 100 not eliminated by mod 3 or mod 7. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n % 3 ≠ 1 → n % 7 ≠ 2 →
    (f n).Prime → f n ≠ 4253 → ¬ (2 ^ f n - 1).Prime

section Helpers

private theorem f_not_prime_of_mod_three {n : ℕ} (hn : 1 ≤ n) (h3 : n % 3 = 1) :
    ¬ (f n).Prime := by
  have hdvd : 3 ∣ f n := by
    refine ⟨2 * (n / 3) ^ 2 * 3 + 22 * (n / 3) * 3 + 31, ?_⟩
    have hn_eq : n = 3 * (n / 3) + 1 := by omega
    unfold f
    conv_lhs => rw [hn_eq]
    ring
  have hgt : 3 < f n := by
    unfold f
    nlinarith
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd
  omega

private theorem f_not_prime_of_mod_seven {n : ℕ} (hn : 1 ≤ n) (h7 : n % 7 = 2) :
    ¬ (f n).Prime := by
  have hdvd : 7 ∣ f n := by
    refine ⟨14 * (n / 7) ^ 2 + 70 * (n / 7) + 23, ?_⟩
    have hn_eq : n = 7 * (n / 7) + 2 := by omega
    unfold f
    conv_lhs => rw [hn_eq]
    ring
  have hgt : 7 < f n := by
    unfold f
    nlinarith
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd
  omega

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, k, m =>
      if k = 0 then 1 % m
      else
        let half := powModAux f a (k / 2) m
        let sq := (half * half) % m
        if k % 2 = 0 then sq else (a * sq) % m

private theorem powModAux_eq (f a m : ℕ) :
    ∀ k : ℕ, k < 2 ^ f → powModAux f a k m = a ^ k % m := by
  induction f with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp [powModAux]
  | succ f ih =>
    intro k hk
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hk2 : k / 2 < 2 ^ f := by
        rw [pow_succ'] at hk
        omega
      rw [ih (k / 2) hk2, ← Nat.mul_mod, ← pow_add, show k / 2 + k / 2 = k by omega]
    · have hk2 : k / 2 < 2 ^ f := by
        rw [pow_succ'] at hk
        omega
      rw [ih (k / 2) hk2]
      conv_rhs => rw [show k = (k / 2 + k / 2) + 1 by omega, pow_succ', pow_add]
      simp [Nat.mul_mod]

private theorem not_prime_mersenne_of_powMod {p q : ℕ} (hp : 40 ≤ p)
    (hplt : p < 2 ^ 15) (hq1 : 1 < q) (hqlt : q < 2 ^ 39)
    (hpm : powModAux 15 2 p q = 1) :
    ¬ (2 ^ p - 1).Prime := by
  have hmod : 2 ^ p % q = 1 := by rwa [← powModAux_eq 15 2 q p hplt]
  have hdvd : q ∣ 2 ^ p - 1 := by
    have hdm : q * (2 ^ p / q) + 1 = 2 ^ p := by
      have := Nat.div_add_mod (2 ^ p) q
      omega
    exact ⟨2 ^ p / q, by omega⟩
  have hbig : q < 2 ^ p - 1 := by
    have hpow : 2 ^ 40 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    norm_num at hpow hqlt
    omega
  intro hpr
  rcases (Nat.dvd_prime hpr).mp hdvd with rfl | rfl <;> omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243891.main := by
  intro h1 h2 n hn hp hne
  by_cases h3 : n % 3 = 1
  · exact absurd hp (f_not_prime_of_mod_three hn h3)
  by_cases h7 : n % 7 = 2
  · exact absurd hp (f_not_prime_of_mod_seven hn h7)
  by_cases h3n : n = 3
  · subst h3n
    rw [show f 3 = 233 by norm_num [f]]
    exact not_prime_mersenne_of_powMod (q := 1399) (by decide) (by decide) (by decide) (by norm_num) (by decide)
  by_cases h11n : n = 11
  · subst h11n
    rw [show f 11 = 953 by norm_num [f]]
    exact not_prime_mersenne_of_powMod (q := 343081) (by decide) (by decide) (by decide) (by norm_num) (by decide)
  by_cases h20n : n = 20
  · subst h20n
    rw [show f 20 = 2069 by norm_num [f]]
    exact not_prime_mersenne_of_powMod (q := 326903) (by decide) (by decide) (by decide) (by norm_num) (by decide)
  by_cases h21n : n = 21
  · subst h21n
    rw [show f 21 = 2213 by norm_num [f]]
    exact not_prime_mersenne_of_powMod (q := 53113) (by decide) (by decide) (by decide) (by norm_num) (by decide)
  by_cases h100 : n ≤ 100
  · exact h1 n hn h100 h3 h7 h3n h11n h20n h21n hp hne
  · exact h2 n (by omega) h3 h7 hp hne

end OMA.R_oeis_a243891_R1
