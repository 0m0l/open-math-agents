import OMAReductions.R_wp_agrawal_s_conjecture_R1

/-!
# Agrawal's conjecture — chain A, step H4, second reduction

`H4` asks: from `p ^ k ∣ n ^ 2 - 1` (plus the Fermat/Wieferich data and the
polynomial congruence with modulus `p ^ (k + 1)`) conclude `p ^ (k + 1) ∣ n ^ 2 - 1`.

Two observations shape the split.

* If the valuation of `n ^ 2 - 1` at `p` is already at least `k + 1`, the
  conclusion is *immediate* and no hypothesis is needed.  So the step only has
  content at valuation exactly `k`.  `main` closes that trivial branch.

* For odd `p`, `p ^ k ∣ n ^ 2 - 1 = (n - 1) * (n + 1)` and
  `gcd (n - 1) (n + 1) ∣ 2`, so the `p`-adic valuation is carried entirely by
  *one* of `n - 1`, `n + 1`: either `p ^ k ∣ n - 1` or `p ^ k ∣ n + 1`.
  `main` derives this dichotomy (coprimality plus
  `Nat.Coprime.dvd_of_dvd_mul_right`), so the remaining question is a
  *one-sided* lifting problem `n ≡ ±1 (mod p ^ k) ⟹ n ≡ ±1 (mod p ^ (k + 1))`,
  which is exactly the shape of an LTE / Wieferich argument.

* The prime `p = 2` is genuinely different: `gcd (n - 1) (n + 1) = 2` shares the
  prime, so the two factors are not separated by coprimality and the `2`-adic
  valuation splits evenly instead (`ν₂(n ^ 2 - 1) = 2 ν₂(n - 1) + 1` for odd
  `n`).  It therefore keeps a branch of its own.

Hence:

* `H1` — the case `p = 2`;
* `H2` — odd `p` with `p ^ k ∣ n - 1`;
* `H3` — odd `p` with `p ^ k ∣ n + 1`.

`main` proves the trivial-valuation case and the dichotomy, and dispatches.
-/

open Polynomial

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R2

/-- For an odd prime `p`, `p ^ k ∣ n ^ 2 - 1` forces `p ^ k ∣ n - 1` or
`p ^ k ∣ n + 1`: the two factors are coprime away from `2`. -/
private lemma pow_dvd_or_of_odd {n p k : ℕ} (hn : 1 < n) (hp : p.Prime) (hpo : Odd p)
    (hk : 0 < k) (h : p ^ k ∣ n ^ 2 - 1) : p ^ k ∣ n - 1 ∨ p ^ k ∣ n + 1 := by
  have hpne : p ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hpo
    omega
  have hfac : (n - 1) * (n + 1) = n ^ 2 - 1 := by
    rw [Nat.sub_mul, one_mul, Nat.mul_succ, pow_two]
    omega
  have hmul : p ^ k ∣ (n - 1) * (n + 1) := by
    rw [hfac]
    exact h
  have hpow : p ∣ (n - 1) * (n + 1) :=
    (dvd_pow_self p (by omega)).trans hmul
  rcases hp.dvd_mul.mp hpow with hleft | hright
  · left
    have hnot : ¬ p ∣ n + 1 := by
      intro hcon
      have hsub : p ∣ (n + 1) - (n - 1) :=
        Nat.dvd_sub hcon hleft
      have htwo : p ∣ 2 := by
        rwa [show n + 1 - (n - 1) = 2 by omega] at hsub
      rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h1 | h2
      · exact hp.ne_one h1
      · exact hpne h2
    have hcop : Nat.Coprime (p ^ k) (n + 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
    exact hcop.dvd_of_dvd_mul_right hmul
  · right
    have hnot : ¬ p ∣ n - 1 := by
      intro hcon
      have hsub : p ∣ (n + 1) - (n - 1) :=
        Nat.dvd_sub hright hcon
      have htwo : p ∣ 2 := by
        rwa [show n + 1 - (n - 1) = 2 by omega] at hsub
      rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h1 | h2
      · exact hp.ne_one h1
      · exact hpne h2
    have hcop : Nat.Coprime (p ^ k) (n - 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
    have hmul' : p ^ k ∣ (n + 1) * (n - 1) := by
      rwa [Nat.mul_comm]
    exact hcop.dvd_of_dvd_mul_right hmul'

/-- `H4` restricted to `p = 2`.  The two factors `n - 1`, `n + 1` share the
prime, so the `2`-adic valuation splits as `ν₂(n² - 1) = 2ν₂(n - 1) + 1` and a
separate argument is needed. -/
def H1 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p = 2 → p ^ (k + 1) ∣ n ^ 2 - 1

/-- Odd `p` with `p ^ k ∣ n - 1`: the lifting is one-sided at `n - 1`. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    Odd p → p ^ k ∣ n - 1 → p ^ (k + 1) ∣ n ^ 2 - 1

/-- Odd `p` with `p ^ k ∣ n + 1`: the lifting is one-sided at `n + 1`. -/
def H3 : Prop :=
  ∀ n p k : ℕ, 1 < n → ¬ n.Prime → p.Prime → Nat.Coprime n p →
    ((p = 2 ∧ 3 ≤ k) ∨ (3 ≤ p ∧ 1 ≤ k)) →
    p ^ k ∣ n ^ 2 - 1 →
    (p ^ (k + 1) + 1) * n.minFac ≤ n →
    (Odd n → (p ^ (k + 1) + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p ^ (k + 1) < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ (p ^ (k + 1)) - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    Odd p → p ^ k ∣ n + 1 → p ^ (k + 1) ∣ n ^ 2 - 1

theorem main : H1 → H2 → H3 → OMA.R_wp_agrawal_s_conjecture_R1.H4 := by
  intro h1 h2 h3 n p k hn hnp hp hc hcond hpk hbound hodd hpow hfer hwie hpoly
  by_cases hbig : p ^ (k + 1) ∣ n ^ 2 - 1
  · exact hbig
  · by_cases hp2 : p = 2
    · exact h1 n p k hn hnp hp hc hcond hpk hbound hodd hpow hfer hwie hpoly hp2
    · have hpo : Odd p := hp.odd_of_ne_two hp2
      have hk : 0 < k := by
        rcases hcond with ⟨-, hk⟩ | ⟨-, hk⟩
        · omega
        · omega
      rcases pow_dvd_or_of_odd hn hp hpo hk hpk with hleft | hright
      · exact h2 n p k hn hnp hp hc hcond hpk hbound hodd hpow hfer hwie hpoly hpo hleft
      · exact h3 n p k hn hnp hp hc hcond hpk hbound hodd hpow hfer hwie hpoly hpo hright

end OMA.R_wp_agrawal_s_conjecture_R1_H4_R2
