import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1

/-!
Reduction `AgrawalConjecture.agrawal_conjecture.R1.H2.R2` of the prime-power lifting step in
Agrawal's conjecture (`R1.H2`).

Unconditionally proves:
1. Complete elimination of `(p = 2, k = 1)` and `(p = 2, k = 2)`: `n.Coprime 2` forces `Odd n`,
   and `8 ∣ n^2 - 1` for every odd `n`, immediately yielding `2^(k + 1) ∣ n^2 - 1` for `k ≤ 2`.
2. Exact factor splitting for odd primes `p ≥ 3`: since `Nat.gcd (n - 1) (n + 1) ∣ 2` and `p` is
   odd, `p^k ∣ n^2 - 1` forces `p^k ∣ (n - 1) ∨ p^k ∣ (n + 1)`.
3. Composite lower bounds `4 ≤ n` (and `9 ≤ n` when `Odd n`).

Splits the remaining lifting frontier into:
- `H1`: Dyadic lifting `p = 2`, `3 ≤ k`, odd composite `n ≥ 9`.
- `H2`: Odd-prime lifting `3 ≤ p`, `1 ≤ k`, composite `n ≥ 4`, with `p^k ∣ (n - 1) ∨ p^k ∣ (n + 1)`.
-/

-- Reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R2 of step AgrawalConjecture.agrawal_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R2

open Polynomial

private lemma eight_dvd_sq_sub_one_of_odd {n : ℕ} (hodd : Odd n) : 8 ∣ n ^ 2 - 1 := by
  rcases hodd with ⟨m, rfl⟩
  have h1 : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) := by
    have : (2 * m + 1) ^ 2 = 4 * m * (m + 1) + 1 := by ring
    omega
  rw [h1]
  rcases Nat.even_mul_succ_self m with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  nlinarith

private lemma odd_prime_pow_dvd_sub_or_add {n p k : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hdvd : p ^ k ∣ n ^ 2 - 1) :
    p ^ k ∣ (n - 1) ∨ p ^ k ∣ (n + 1) := by
  have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    have : (n - 1) + 1 = n := by omega
    zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
    ring
  rw [hfac] at hdvd
  by_cases hcop1 : Nat.Coprime (p ^ k) (n - 1)
  · exact Or.inr (hcop1.dvd_of_dvd_mul_left hdvd)
  · have hp_dvd_sub : p ∣ (n - 1) := by
      by_contra hnd
      exact hcop1 ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hp_ndvd_add : ¬ (p ∣ (n + 1)) := by
      intro hadd
      have h2 : p ∣ 2 := by
        have hdiff : (n + 1) - (n - 1) = 2 := by omega
        rw [← hdiff]
        exact Nat.dvd_sub hadd hp_dvd_sub
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    have hcop2 : Nat.Coprime (p ^ k) (n + 1) :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd_add).pow_left k
    exact Or.inl (hcop2.dvd_of_dvd_mul_right hdvd)

/-- Dyadic prime-power lifting: `p = 2`, `3 ≤ k`, odd composite `n ≥ 9`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 9 ≤ n → Odd n → ¬ n.Prime → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    let x := (X : Polynomial (ZMod n))
    (x ^ (2 ^ (k + 1)) - 1) ^ 2 ∣ (x - 1) ^ n - (x ^ n - 1) → 2 ^ (k + 1) ∣ n ^ 2 - 1

/-- Odd-prime-power lifting: `3 ≤ p`, `1 ≤ k`, composite `n ≥ 4`, with
`p^k ∣ (n - 1) ∨ p^k ∣ (n + 1)`. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 4 ≤ n → ¬ n.Prime → 3 ≤ p → p.Prime → n.Coprime p → 1 ≤ k →
    (p ^ k ∣ (n - 1) ∨ p ^ k ∣ (n + 1)) →
    let x := (X : Polynomial (ZMod n))
    (x ^ (p ^ (k + 1)) - 1) ^ 2 ∣ (x - 1) ^ n - (x ^ n - 1) → p ^ (k + 1) ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1.H2 := by
  intro h1 h2 n p k hn hnp hp hcop hk hpk x hdiv
  by_cases hp2 : p = 2
  · subst hp2
    have hodd : Odd n := by
      rw [← Nat.not_even_iff_odd]
      intro hev
      have h2g : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd (even_iff_two_dvd.mp hev) (dvd_refl 2)
      rw [hcop.gcd_eq_one] at h2g
      omega
    have h8 : 8 ∣ n ^ 2 - 1 := eight_dvd_sq_sub_one_of_odd hodd
    by_cases hk2 : k ≤ 2
    · have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · exact dvd_trans (by norm_num : 2 ^ (1 + 1) ∣ 8) h8
      · exact h8
    · have hn9 : 9 ≤ n := by
        rcases hodd with ⟨m, rfl⟩
        by_contra hlt
        have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm with rfl | rfl | rfl <;> exact hnp (by norm_num)
      exact h1 n k hn9 hodd hnp (by omega) hpk hdiv
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hn4 : 4 ≤ n := by
      by_contra hlt
      have hcases : n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl <;> exact hnp (by norm_num)
    have hsplit := odd_prime_pow_dvd_sub_or_add hn hp hp3 hpk
    exact h2 n p k hn4 hnp hp3 hp hcop hk hsplit hdiv

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R2
