import OMAReductions.R_CramerConjecture_cramer_conjecture_R2_H2_R1
open Nat

-- Credit: @Oceanswave

/-!
# Proof of `CramerConjecture.cramer_conjecture.R2.H2.R1.H1`

We prove that any dyadic-block short-interval prime bound `(C, k₀)` yields
`primeGap n ≤ C * (log 2 (nth Nat.Prime n)) ^ 2` for all `n ≥ 2 ^ k₀`:
since `nth Nat.Prime` is strictly monotone, `2 ^ k₀ ≤ n ≤ p_n`, so `k := log 2 p_n ≥ k₀`
and `p_n ∈ [2^k, 2^(k+1))`; any prime `p ∈ (p_n, p_n + C * k^2]` bounds `p_{n+1} ≤ p`.
-/

private lemma le_nth_prime (n : ℕ) : n ≤ nth Nat.Prime n := by
  induction n with
  | zero => exact zero_le (nth Nat.Prime 0)
  | succ n ih =>
    have hlt : nth Nat.Prime n < nth Nat.Prime (n + 1) :=
      nth_strictMono infinite_setOfPred_prime (lt_succ_self n)
    omega

private lemma nth_prime_succ_le_of_prime {n q : ℕ} (hq : q.Prime)
    (hlt : nth Nat.Prime n < q) : nth Nat.Prime (n + 1) ≤ q := by
  have hinf := infinite_setOfPred_prime
  have hc : count Nat.Prime (nth Nat.Prime n + 1) = n + 1 := by
    rw [count_succ, count_nth_of_infinite hinf, if_pos (prime_nth_prime n)]
  have hle : n + 1 ≤ count Nat.Prime q := hc ▸ count_monotone _ hlt
  calc nth Nat.Prime (n + 1) ≤ nth Nat.Prime (count Nat.Prime q) :=
        nth_monotone hinf hle
    _ = q := nth_count hq

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1.H1 := by
  intro C k₀ hblk n hn
  let pn : ℕ := nth Nat.Prime n
  have hpn_ge : 2 ^ k₀ ≤ pn := hn.trans (le_nth_prime n)
  let k : ℕ := log 2 pn
  have hk_ge : k₀ ≤ k := by
    have hlog := log_mono_right (b := 2) hpn_ge
    rwa [log_pow (by norm_num : 1 < 2)] at hlog
  have hlo : 2 ^ k ≤ pn := pow_log_le_self 2 (prime_nth_prime n).ne_zero
  have hhi : pn < 2 ^ (k + 1) := lt_pow_succ_log_self (by norm_num : 1 < 2) pn
  obtain ⟨q, hqp, hpn_lt_q, hq_le⟩ := hblk k hk_ge pn hlo hhi
  have hsucc_le : nth Nat.Prime (n + 1) ≤ q := nth_prime_succ_le_of_prime hqp hpn_lt_q
  change nth Nat.Prime (n + 1) - pn ≤ C * k ^ 2
  omega
