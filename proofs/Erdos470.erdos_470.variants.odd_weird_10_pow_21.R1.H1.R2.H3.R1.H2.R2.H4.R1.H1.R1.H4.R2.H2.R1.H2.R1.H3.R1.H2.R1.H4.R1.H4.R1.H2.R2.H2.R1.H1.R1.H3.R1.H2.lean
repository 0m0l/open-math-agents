import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1

/-!
# Cutoff-45 Closure for `[(3,4,true),(5,2,false),(23,1,false),(43,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2`:
`closes [(3,4,true),(5,2,false),(23,1,false),(43,1,false)] 45 3 (10^21)`.

## Proof structure
1. **Boundary and size bounds:**
   - `45` is composite and tail primes are odd, giving `47 ≤ p1`, `49 ≤ p2`, `51 ≤ p3`.
   - From `n < 10^21` and `2025 * 23 * 43 ≤ M`, `p1 ≤ 79335` and `p2 ≤ 3259420`.
2. **Unconditional `GoodCov` lifting from `2025 = 3^4 * 5^2` to `Δ = 2`:**
   - `base2025_goodCov` covers `[0, 1703]` in `(2025).divisors` outside `{2, 7, 11, 22}`
     (from a 9-element seed `[1, 3, 5, 9, 15, 25, 27, 45, 75]` + 5-step insert chain
     `[81, 135, 225, 405, 675]`).
   - Lifting via `goodCov_mul_res_pow` across `5^(e5 - 2)` (residue witnesses `≤ 12` in
     `(81).divisors`), then via `goodCov_mul_prime_pow_sig` (exploiting the fact that `{2, 7, 11, 22}`
     has no consecutive gaps so only `2 * p + 22 ≤ U` is required, scaling `U` by `σ(p^a)`) across
     `23^e23`, `43^e43`, `p1^a1`, `p2^a2` yields `GoodCov M2.divisors U5` with
     `6812 * S2 < 15125 * U5` and `4316083200 ≤ U5`.
   - For `p3^a3`: if `2 * p3 + 22 ≤ U5`, one further `goodCov_mul_prime_pow_sig` step covers `Δ`;
     if `U5 < 2 * p3 + 22`, then `a3 = 1` (by size), `D2 = 2 * M2 - S2 ≠ 1` (since `Odd S2` forces
     `e23, e43, a1, a2 ≥ 2` and `M2 > 10^16`), `D2 ≥ 3` implies `Δ ≤ U5`, and `D2 = 2` with `U5 < Δ`
     gives `23 ≤ Δ - p3 ≤ U5`, representing `Δ = p3 + (Δ - p3)` as a subset sum of `n.properDivisors`.
   - Hence `Δ ∈ {2, 7, 11, 22}`. Since `11 ∣ 121 = σ(3^4) ∣ σ(n)` and `11 ∤ n`, `11 ∤ Δ`, leaving
     `Δ ∈ {2, 7}`. If `Δ = 7`, then `Odd σ(n)` forces `e23, e43, a1, a2, a3 ≥ 2` and `e43 ≠ 2, 3`
     (as `3 ∣ σ(43^2)` and `2 ∣ σ(43^3)`), so `e43 ≥ 4` and `n > 5 * 10^22 > 10^21`, contradiction.
     Thus `Δ = 2`.
3. **Unitary-divisor `gcd = 1`, `mod 3` exclusion, and 4-shard zero-`Nat.sqrt` certificate:**
   - Since `Odd n` and `Δ = 2`, every unitary divisor `M_k ∣ n` with `S_k = σ(M_k) ∣ σ(n)` satisfies
     `Nat.gcd M_k S_k = 1`.
   - Because `3 ∣ M1` and `σ(n) = 2 * n + 2 ≡ 2 (mod 3)`, whenever `S1 % 3 = 1` the case `a2 = a3 = 1`
     is impossible, forcing `M1 * p2^2 * (p2 + 2) < 10^21`.
   - Combined with `4 * M1 * S1^2 < D1^2 * 10^21`, `notDiv43`, `(p2 + 1) % 3, 5 ≠ 0`, and
     `unique_p3_ge2`, only `2,487` `notDiv43`-filtered `p2` checks (`1,573` with `gcd = 1`, `130`
     active `a3 ≥ 2` checks) survive across the entire search space. Four tiny `decide +kernel` shards
     certify no solution exists.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `aa0b6a95eb93c54b0bfc71b6d8d1483b2b5a4f56`.
- Adapts pure-`ℕ` `sigmaPE`, `GoodCov` lifting, `bound_4_M1_S1_sq`, `mod_eq_zero_a2_1_a3_1`,
  `unique_p3_ge2`, and zero-`Nat.sqrt` tree certificates from `@bdolan02`'s accepted cutoff-45
  `(3^3, 7+, 23+, 31+, 37+, 43+)` H2 proof.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff45H2_3_5_23_43

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma nat_mul_lt_mul {a b c d : ℕ} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_lt h1 h2

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, add_comm]

private lemma sigmaPE_succ_eq (p k : ℕ) :
    sigmaPE p k * p + 1 = sigmaPE p (k + 1) := by
  induction k with
  | zero => simp [sigmaPE, add_comm]
  | succ m ih =>
    rw [sigmaPE, add_mul, show sigmaPE p m * p + p ^ (m + 1) * p + 1 =
      (sigmaPE p m * p + 1) + p ^ (m + 1) * p by ring, ih, ← pow_succ]
    rfl

private lemma sigmaPE_ge_pow_add_one {p e : ℕ} (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [sigmaPE]
    have hpos : 1 ≤ sigmaPE p k := sigmaPE_pos p k
    omega

private lemma sigmaPE_mul_pred_eq {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    rw [sigmaPE, add_mul]
    have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
      rw [← mul_add_one, Nat.sub_add_cancel hp, ← pow_succ]
    have h2 : k + 1 + 1 = k + 2 := by omega
    rw [h2]; omega

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h := sigmaPE_mul_pred_eq (by omega : 1 ≤ p) e
  omega

private lemma sigmaPE_ratio_mono {p a b : ℕ} (hp : 1 < p) (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : sigmaPE p (a + k) * p ^ (a + k + 1) ≤ sigmaPE p (a + k + 1) * p ^ (a + k) := by
      have hlt := sigmaPE_mul_pred_lt hp (a + k)
      have h1 : sigmaPE p (a + k) * p ≤ sigmaPE p (a + k) + p ^ (a + k + 1) := by
        have hsub : sigmaPE p (a + k) * (p - 1) + sigmaPE p (a + k) = sigmaPE p (a + k) * p := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
      have h2 : sigmaPE p (a + k) * p * p ^ (a + k) ≤
          (sigmaPE p (a + k) + p ^ (a + k + 1)) * p ^ (a + k) :=
        Nat.mul_le_mul_right _ h1
      have h3 : sigmaPE p (a + k) * p ^ (a + k + 1) = sigmaPE p (a + k) * p * p ^ (a + k) := by
        rw [pow_succ]; ring
      rw [h3]; exact h2
    have hpos : 0 < p ^ (a + k) := Nat.pow_pos (by omega)
    have hchain : sigmaPE p a * p ^ (a + k + 1) * p ^ (a + k) ≤
        sigmaPE p (a + k + 1) * p ^ a * p ^ (a + k) := by
      calc sigmaPE p a * p ^ (a + k + 1) * p ^ (a + k)
          = (sigmaPE p a * p ^ (a + k)) * p ^ (a + k + 1) := by ring
        _ ≤ (sigmaPE p (a + k) * p ^ a) * p ^ (a + k + 1) := Nat.mul_le_mul_right _ ih
        _ = (sigmaPE p (a + k) * p ^ (a + k + 1)) * p ^ a := by ring
        _ ≤ (sigmaPE p (a + k + 1) * p ^ (a + k)) * p ^ a := Nat.mul_le_mul_right _ hstep
        _ = sigmaPE p (a + k + 1) * p ^ a * p ^ (a + k) := by ring
    exact Nat.le_of_mul_le_mul_right hchain hpos

private lemma sigmaPE_ge_add_one_mul_pow_pred {p a : ℕ} (hp : 1 < p) (ha : 1 ≤ a) :
    (p + 1) * p ^ (a - 1) ≤ sigmaPE p a := by
  have h1 := sigmaPE_ratio_mono hp ha
  rw [sigmaPE_one, pow_one] at h1
  have hpow : p ^ a = p * p ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow] at h1
  have h2 : (p + 1) * p ^ (a - 1) * p ≤ sigmaPE p a * p := by
    calc (p + 1) * p ^ (a - 1) * p = (p + 1) * (p * p ^ (a - 1)) := by ring
      _ ≤ sigmaPE p a * p := h1
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

private lemma sigmaPE_ratio_lt_of_ge {c p : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp : 1 < p := lt_of_lt_of_le hc hcp
  have h1 := sigmaPE_mul_pred_lt hp a
  have h2 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h3 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    calc sigmaPE p a * (c - 1) * (p - 1)
        = (sigmaPE p a * (p - 1)) * (c - 1) := by ring
      _ < p ^ (a + 1) * (c - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ a * (p * (c - 1)) := by rw [pow_succ]; ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = c * p ^ a * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma coprime_of_prime_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    Nat.Coprime p q := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  exact absurd (Nat.le_of_dvd hq.pos hdvd) (by omega)

private lemma not_dvd_of_coprime_prime {m p : ℕ} (hp : p.Prime) (hc : Nat.Coprime m p) :
    ¬ p ∣ m :=
  (hp.coprime_iff_not_dvd).mp hc.symm

private lemma sum_divisors_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (∑ d ∈ (a * b).divisors, d) = ArithmeticFunction.sigma 1 (a * b) := by
    simp [ArithmeticFunction.sigma_apply]
  have h2 : (∑ d ∈ a.divisors, d) = ArithmeticFunction.sigma 1 a := by
    simp [ArithmeticFunction.sigma_apply]
  have h3 : (∑ d ∈ b.divisors, d) = ArithmeticFunction.sigma 1 b := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h1, h2, h3]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {T : Finset ℕ}
    (hTsub : T ⊆ n.divisors) (hTsum : ∑ d ∈ T, d < n) :
    T ⊆ n.properDivisors := by
  intro d hd
  have hd_div := hTsub hd
  rw [Nat.mem_properDivisors]
  refine ⟨Nat.dvd_of_mem_divisors hd_div, ?_⟩
  have hle : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  omega

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) {T : Finset ℕ}
    (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : (∑ d ∈ n.properDivisors, d) + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsplit : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hTsub
  omega

private lemma p1_cap_of_abundant {M S p1 a1 p2 a2 p3 a3 : ℕ}
    (hSpos : 0 < S) (hSdef : S < 2 * M) (hp1 : 1 < p1) (hp12 : p1 ≤ p2) (hp13 : p1 ≤ p3)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    (2 * M - S) * p1 < 6 * M := by
  have hr1 := sigmaPE_ratio_lt_of_ge hp1 le_rfl a1
  have hr2 := sigmaPE_ratio_lt_of_ge hp1 hp12 a2
  have hr3 := sigmaPE_ratio_lt_of_ge hp1 hp13 a3
  have hmul : sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 - 1)) * (sigmaPE p3 a3 * (p1 - 1)) <
      (p1 * p1 ^ a1) * (p1 * p2 ^ a2) * (p1 * p3 ^ a3) :=
    nat_mul_lt_mul (nat_mul_lt_mul hr1 hr2) hr3
  have hmulS := Nat.mul_lt_mul_of_pos_left hmul hSpos
  have hpow_pos : 0 < (p1 - 1) ^ 3 := Nat.pow_pos (by omega)
  have hab' := Nat.mul_lt_mul_of_pos_right hab hpow_pos
  have hcomb : 2 * M * (p1 - 1) ^ 3 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S * p1 ^ 3 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    calc 2 * M * (p1 - 1) ^ 3 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
        = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (p1 - 1) ^ 3 := by ring
      _ < S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p1 - 1) ^ 3 := hab'
      _ = S * (sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 - 1)) * (sigmaPE p3 a3 * (p1 - 1))) := by
          ring
      _ < S * ((p1 * p1 ^ a1) * (p1 * p2 ^ a2) * (p1 * p3 ^ a3)) := hmulS
      _ = S * p1 ^ 3 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
  have hcube : 2 * M * (p1 - 1) ^ 3 < S * p1 ^ 3 := Nat.lt_of_mul_lt_mul_right hcomb
  have hsub_cube : p1 ^ 3 ≤ (p1 - 1) ^ 3 + 3 * p1 ^ 2 := by
    obtain ⟨q, rfl⟩ : ∃ q, p1 = q + 1 := ⟨p1 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h1 : 2 * M * p1 ^ 3 < S * p1 ^ 3 + 6 * M * p1 ^ 2 := by
    have h2 : 2 * M * p1 ^ 3 ≤ 2 * M * (p1 - 1) ^ 3 + 6 * M * p1 ^ 2 := by
      calc 2 * M * p1 ^ 3 ≤ 2 * M * ((p1 - 1) ^ 3 + 3 * p1 ^ 2) := Nat.mul_le_mul_left _ hsub_cube
        _ = 2 * M * (p1 - 1) ^ 3 + 6 * M * p1 ^ 2 := by ring
    omega
  set D := 2 * M - S
  have hD_eq : D + S = 2 * M := by omega
  have h2 : D * p1 * p1 ^ 2 < 6 * M * p1 ^ 2 := by
    have hexp : 2 * M * p1 ^ 3 = D * p1 * p1 ^ 2 + S * p1 ^ 3 := by
      rw [← hD_eq]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma p2_cap_of_abundant {M1 S1 p2 a2 p3 a3 : ℕ}
    (hS1pos : 0 < S1) (hS1def : S1 < 2 * M1) (hp2 : 1 < p2) (hp23 : p2 ≤ p3)
    (hab : 2 * (M1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    (2 * M1 - S1) * p2 < 4 * M1 := by
  have hr2 := sigmaPE_ratio_lt_of_ge hp2 le_rfl a2
  have hr3 := sigmaPE_ratio_lt_of_ge hp2 hp23 a3
  have hmul : sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 - 1)) <
      (p2 * p2 ^ a2) * (p2 * p3 ^ a3) := nat_mul_lt_mul hr2 hr3
  have hmulS := Nat.mul_lt_mul_of_pos_left hmul hS1pos
  have hpow_pos : 0 < (p2 - 1) ^ 2 := Nat.pow_pos (by omega)
  have hab' := Nat.mul_lt_mul_of_pos_right hab hpow_pos
  have hcomb : 2 * M1 * (p2 - 1) ^ 2 * (p2 ^ a2 * p3 ^ a3) <
      S1 * p2 ^ 2 * (p2 ^ a2 * p3 ^ a3) := by
    calc 2 * M1 * (p2 - 1) ^ 2 * (p2 ^ a2 * p3 ^ a3)
        = 2 * (M1 * p2 ^ a2 * p3 ^ a3) * (p2 - 1) ^ 2 := by ring
      _ < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p2 - 1) ^ 2 := hab'
      _ = S1 * (sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 - 1))) := by ring
      _ < S1 * ((p2 * p2 ^ a2) * (p2 * p3 ^ a3)) := hmulS
      _ = S1 * p2 ^ 2 * (p2 ^ a2 * p3 ^ a3) := by ring
  have hsq : 2 * M1 * (p2 - 1) ^ 2 < S1 * p2 ^ 2 := Nat.lt_of_mul_lt_mul_right hcomb
  have hsub_sq : p2 ^ 2 ≤ (p2 - 1) ^ 2 + 2 * p2 := by
    obtain ⟨q, rfl⟩ : ∃ q, p2 = q + 1 := ⟨p2 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h1 : 2 * M1 * p2 ^ 2 < S1 * p2 ^ 2 + 4 * M1 * p2 := by
    have h2 : 2 * M1 * p2 ^ 2 ≤ 2 * M1 * (p2 - 1) ^ 2 + 4 * M1 * p2 := by
      calc 2 * M1 * p2 ^ 2 ≤ 2 * M1 * ((p2 - 1) ^ 2 + 2 * p2) := Nat.mul_le_mul_left _ hsub_sq
        _ = 2 * M1 * (p2 - 1) ^ 2 + 4 * M1 * p2 := by ring
    omega
  set D1 := 2 * M1 - S1
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have h2 : D1 * p2 * p2 < 4 * M1 * p2 := by
    have hexp : 2 * M1 * p2 ^ 2 = D1 * p2 * p2 + S1 * p2 ^ 2 := by
      rw [← hD1_eq]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

/- ### Part 2: `GoodCov` for `2025`, `res5_cover`, and 1-gap prime-power lifting -/

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 7 || s == 11 || s == 22

private lemma isGap_false_of_ge23 {s : ℕ} (hs : 23 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private lemma isGap_pred_false {q : ℕ} (hq : isGap q = true) :
    2 ≤ q ∧ isGap (q - 1) = false := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with ((rfl | rfl) | rfl) | rfl <;> decide

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ x ∈ S, x = s

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s ≤ U, isGap s = false → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound : ∀ {ds : List ℕ} {t : ℕ},
    ds.Nodup → canMake ds t = true → HasSum ds.toFinset t
  | [], t, _, h => by
    simp only [canMake, beq_iff_eq] at h
    subst h
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, t, hnd, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    simp only [canMake] at h
    split_ifs at h with hle
    · rw [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases canMake_sound hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hxS)))
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases canMake_sound hds_nd h2 with ⟨S, hSsub, hSsum⟩
        refine ⟨S, fun x hx => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩
    · rcases canMake_sound hds_nd h with ⟨S, hSsub, hSsum⟩
      refine ⟨S, fun x hx => List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩

private def seed9List : List ℕ := [1, 3, 5, 9, 15, 25, 27, 45, 75]

private def extra5List : List ℕ := [81, 135, 225, 405, 675]

private lemma seed9_goodCov : GoodCov seed9List.toFinset 182 := by
  have hchk : (List.range 183).all
      (fun s => isGap s || canMake seed9List s) = true := by
    decide +kernel
  have hnd : seed9List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 183 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 182 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 23 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge23 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 22) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 182 ≤ U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hU hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 (by omega) hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base2025_goodCov : GoodCov (2025 : ℕ).divisors 1703 := by
  have hchk : checkInsertChain 182 extra5List = true := by decide
  have hnd : extra5List.Nodup := by decide
  have hdisj : ∀ d ∈ extra5List, d ∉ seed9List.toFinset := by decide
  have hsum : 182 + extra5List.sum = 1703 := by decide
  have hcov := goodCov_chain seed9_goodCov (le_refl 182) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed9List.toFinset ∪ extra5List.toFinset ⊆ (2025 : ℕ).divisors := by
    have hall : (seed9List ++ extra5List).all (fun d => decide (2025 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed9List ++ extra5List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 23 * p + B ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hR_sub : r.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) hr_dvd) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint r.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · rcases hres (s % p) (Nat.mod_lt s hppos) with ⟨t, htB, htmod, htSum⟩
      have hsub_ge : 23 * p ≤ s - t := by omega
      have hq_lo : 23 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have hs' : s = p * (s / p) + s % p := (Nat.div_add_mod s p).symm
          have ht' : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
          have hsub : s - t = p * (s / p - t / p) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [hsub, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge23 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩

private def div81List : List ℕ := [1, 3, 9]

private def res5Table : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 12), (3, 3), (4, 4)]

private lemma res5_cover :
    ∀ j < 5, ∃ s ≤ 12, s % 5 = j ∧ HasSum (81 : ℕ).divisors s := by
  have hchk : (List.range 5).all (fun j =>
      res5Table.any (fun p => decide (p.1 = j ∧ p.2 ≤ 12 ∧ p.2 % 5 = j) &&
        canMake div81List p.2)) = true := by
    decide +kernel
  have hnd : div81List.Nodup := by decide
  have hsub : div81List.toFinset ⊆ (81 : ℕ).divisors := by
    have hall : div81List.all (fun d => decide (81 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro j hj
  have h1 := List.all_eq_true.mp hchk j (List.mem_range.mpr hj)
  rcases List.any_eq_true.mp h1 with ⟨⟨_, s⟩, _, hcond⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨_, hsle, hsmod⟩, hmk⟩
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨s, hsle, hsmod, ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩⟩

private lemma goodCov_mul_prime_pow_sig {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (_hU : 23 ≤ U) (hstep : 2 * p + 22 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * sigmaPE p e) := by
  induction e with
  | zero => simpa [sigmaPE] using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    set V := U * sigmaPE p e
    have hV_ge : U ≤ V := Nat.le_mul_of_pos_right U (sigmaPE_pos p e)
    have hbound_eq : U * sigmaPE p (e + 1) = U + p * V := by
      rw [← sigmaPE_succ_eq p e]; dsimp [V]; ring
    intro s hs hgap
    rw [hbound_eq] at hs
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · by_cases hmid : s ≤ p * V + 22
      · set q0 := (s - 23) / p
        set r0 := 23 + (s - 23) % p
        have hmod_lt : (s - 23) % p < p := Nat.mod_lt _ hppos
        have hdecomp0 : r0 + p * q0 = s := by
          dsimp only [r0, q0]
          have hdiv := Nat.div_add_mod (s - 23) p
          omega
        have hq0_lt : q0 < V := by
          dsimp only [q0]
          exact (Nat.div_lt_iff_lt_mul hppos).mpr (by rw [mul_comm]; omega)
        by_cases hqg : isGap q0 = false
        · have hr0_lo : 23 ≤ r0 := by omega
          have hr0_hi : r0 ≤ U := by omega
          have htSum := hcov r0 hr0_hi (isGap_false_of_ge23 hr0_lo)
          have hqSum := ih q0 hq0_lt.le hqg
          have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
          rw [hdecomp0] at hcomb
          rcases hcomb with ⟨S, hSsub, hSsum⟩
          exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩
        · have hqg_t : isGap q0 = true := by cases h : isGap q0 <;> simp_all
          have ⟨hq0_ge2, hq1_ng⟩ := isGap_pred_false hqg_t
          set q := q0 - 1
          set r := r0 + p
          have hr_lo : 23 ≤ r := by omega
          have hr_hi : r ≤ U := by omega
          have hq_le : q ≤ V := by omega
          have hdecomp1 : r + p * q = s := by
            have hmul : p * q + p = p * q0 := by
              rw [← mul_add_one, show q + 1 = q0 by omega]
            omega
          have htSum := hcov r hr_hi (isGap_false_of_ge23 hr_lo)
          have hqSum := ih q hq_le hq1_ng
          have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
          rw [hdecomp1] at hcomb
          rcases hcomb with ⟨S, hSsub, hSsum⟩
          exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩
      · set r := s - p * V
        have hr_lo : 23 ≤ r := by omega
        have hr_hi : r ≤ U := by omega
        have hdecomp : r + p * V = s := by omega
        have htSum := hcov r hr_hi (isGap_false_of_ge23 hr_lo)
        have hqSum := ih V le_rfl (isGap_false_of_ge23 (by omega))
        have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
        rw [hdecomp] at hcomb
        rcases hcomb with ⟨S, hSsub, hSsum⟩
        exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

/- ### Part 3: Pure-`ℕ` helpers for `Δ = 2`, `gcd = 1`, `mod 3`, and exact bounds -/

private lemma delta_mul50_of_sigma_lt {n σ Δ : ℕ}
    (hΔ : σ = 2 * n + Δ) (h1 : σ * 50 < 2 * n * 51) : 50 * Δ < 2 * n := by
  omega

private lemma delta_le_of_mul_50_U6 {n σ U6 Δ : ℕ}
    (hU6 : 6812 * σ < 15125 * U6) (hab : 2 * n < σ) (hΔ : 50 * Δ < 2 * n) :
    Δ ≤ U6 ∧ Δ < n := by
  omega

private lemma subcase_B2_contra {U5 S2 p3 Δ : ℕ}
    (hU5_rat : 6812 * S2 < 15125 * U5) (hU5_ge : 4316083200 ≤ U5)
    (hp3_big : U5 < 2 * p3 + 22) (hΔ_gt : U5 < Δ) (hS2_ge : Δ + 3 * p3 ≤ S2) :
    False := by
  omega

private lemma subcase_B3_bounds {U5 S2 p3 Δ : ℕ}
    (hU5_rat : 6812 * S2 < 15125 * U5) (hU5_ge : 4316083200 ≤ U5)
    (hp3_big : U5 < 2 * p3 + 22) (hΔ_gt : U5 < Δ) (hS2_eq : Δ + 2 * p3 = S2) :
    23 ≤ Δ - p3 ∧ Δ - p3 ≤ U5 ∧ p3 ≤ Δ := by
  omega

private lemma eq_two_or_seven_of_isGap_not_dvd11 {Δ : ℕ}
    (hgap : isGap Δ = true) (hnd11 : ¬ 11 ∣ Δ) :
    Δ = 2 ∨ Δ = 7 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((rfl | rfl) | rfl) | rfl
  · left; rfl
  · right; rfl
  · exact absurd (by decide : (11 : ℕ) ∣ 11) hnd11
  · exact absurd (by decide : (11 : ℕ) ∣ 22) hnd11

private lemma ge_two_of_odd_sigmaPE {q a : ℕ} (hq : Odd q) (ha : 1 ≤ a)
    (hodd : Odd (sigmaPE q a)) : 2 ≤ a := by
  by_contra hlt
  have ha1 : a = 1 := by omega
  subst ha1
  rw [sigmaPE_one] at hodd
  rcases hq with ⟨k, rfl⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma gcd_dvd_delta {M S n σ Δ : ℕ}
    (hM : M ∣ n) (hS : S ∣ σ) (hσ : σ = 2 * n + Δ) :
    Nat.gcd M S ∣ Δ := by
  have hg1 : Nat.gcd M S ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left M S) hM) 2
  have hg2 : Nat.gcd M S ∣ 2 * n + Δ := hσ ▸ dvd_trans (Nat.gcd_dvd_right M S) hS
  exact (Nat.dvd_add_right hg1).mp hg2

private lemma gcd_eq_one_of_odd_delta2 {M S n σ : ℕ}
    (hM : M ∣ n) (hS : S ∣ σ) (hodd : Odd M) (hσ : σ = 2 * n + 2) :
    Nat.gcd M S = 1 := by
  have hd2 : Nat.gcd M S ∣ 2 := gcd_dvd_delta hM hS hσ
  have hdM : Nat.gcd M S ∣ M := Nat.gcd_dvd_left M S
  have hle : Nat.gcd M S ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
  have hpos : 0 < Nat.gcd M S := Nat.pos_of_dvd_of_pos hd2 (by norm_num)
  by_cases h2 : Nat.gcd M S = 2
  · rw [h2] at hdM
    rcases hodd with ⟨k, hk⟩
    rcases hdM with ⟨m, hm⟩
    omega
  · omega

private lemma forbid11_contra {M1 S1 p2 p3 : ℕ}
    (h3M : 3 ∣ M1) (hS1m : S1 % 3 = 1) (hp2m : p2 % 3 ≠ 0) (hp3m : p3 % 3 ≠ 0)
    (hσ : S1 * (p2 + 1) * (p3 + 1) = 2 * (M1 * p2 * p3) + 2) : False := by
  rcases h3M with ⟨k, rfl⟩
  have hrhs : (2 * (3 * k * p2 * p3) + 2) % 3 = 2 := by
    rw [show 2 * (3 * k * p2 * p3) + 2 = 3 * (2 * k * p2 * p3) + 2 by ring]
    omega
  have hlhs : (S1 * (p2 + 1) * (p3 + 1)) % 3 = 2 := by rw [hσ]; exact hrhs
  set q1 := S1 / 3
  set q2 := p2 / 3
  set q3 := p3 / 3
  have hS1_eq : S1 = 3 * q1 + 1 := by have := Nat.div_add_mod S1 3; omega
  have hp2_cases : p2 = 3 * q2 + 1 ∨ p2 = 3 * q2 + 2 := by
    have := Nat.div_add_mod p2 3; omega
  have hp3_cases : p3 = 3 * q3 + 1 ∨ p3 = 3 * q3 + 2 := by
    have := Nat.div_add_mod p3 3; omega
  rcases hp2_cases with h2 | h2 <;> rcases hp3_cases with h3 | h3
  · have hmul : S1 * (p2 + 1) * (p3 + 1) =
        3 * (9 * q1 * q2 * q3 + 6 * q1 * q2 + 6 * q1 * q3 + 3 * q2 * q3 +
          4 * q1 + 2 * q2 + 2 * q3 + 1) + 1 := by rw [hS1_eq, h2, h3]; ring
    rw [hmul] at hlhs; omega
  · have hmul : S1 * (p2 + 1) * (p3 + 1) =
        3 * (S1 * (p2 + 1) * (q3 + 1)) := by rw [h3]; ring
    rw [hmul] at hlhs; omega
  · have hmul : S1 * (p2 + 1) * (p3 + 1) =
        3 * (S1 * (q2 + 1) * (p3 + 1)) := by rw [h2]; ring
    rw [hmul] at hlhs; omega
  · have hmul : S1 * (p2 + 1) * (p3 + 1) =
        3 * (S1 * (q2 + 1) * (p3 + 1)) := by rw [h2]; ring
    rw [hmul] at hlhs; omega

private lemma bound_M2_S2_D2 {M2 S2 p3 a3 : ℕ}
    (_hM2pos : 0 < M2) (ha3 : 1 ≤ a3) (hS2def : S2 < 2 * M2)
    (hnlt : M2 * p3 ^ a3 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + 2) :
    M2 * (S2 - 2) < (2 * M2 - S2) * LIMIT := by
  set D2 := 2 * M2 - S2
  have hge : p3 ^ a3 + 1 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow_add_one ha3
  have h1 : S2 * (p3 ^ a3 + 1) ≤ S2 * sigmaPE p3 a3 := Nat.mul_le_mul_left S2 hge
  have h2 : S2 ≤ D2 * p3 ^ a3 + 2 := by
    have hD2 : D2 * p3 ^ a3 + S2 * p3 ^ a3 = 2 * M2 * p3 ^ a3 := by
      rw [← add_mul, show D2 + S2 = 2 * M2 by omega]
    have hmul : S2 * (p3 ^ a3 + 1) = S2 * p3 ^ a3 + S2 := by ring
    have hassoc : 2 * (M2 * p3 ^ a3) = 2 * M2 * p3 ^ a3 := by ring
    omega
  have h3 : S2 - 2 ≤ D2 * p3 ^ a3 := by omega
  have h4 : M2 * (S2 - 2) ≤ D2 * (M2 * p3 ^ a3) := by
    calc M2 * (S2 - 2) ≤ M2 * (D2 * p3 ^ a3) := Nat.mul_le_mul_left M2 h3
      _ = D2 * (M2 * p3 ^ a3) := by ring
  have hD2pos : 0 < D2 := by omega
  exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_left hnlt hD2pos)

private lemma bound_p2_quad {M1 S1 p2 a2 p3 a3 : ℕ}
    (hM1pos : 0 < M1) (hp2 : 1 < p2) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hS1def : S1 < 2 * M1)
    (hS2def : S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hnlt : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + 2) :
    S1 < (2 * M1 - S1) * p2 ∧
      M1 * p2 * (S1 * (p2 + 1) - 2) < ((2 * M1 - S1) * p2 - S1) * LIMIT := by
  set D1 := 2 * M1 - S1
  set M2 := M1 * p2 ^ a2
  set S2 := S1 * sigmaPE p2 a2
  have hM2pos : 0 < M2 := Nat.mul_pos hM1pos (Nat.pow_pos (by omega))
  have hM2 := bound_M2_S2_D2 hM2pos ha3 hS2def hnlt hσ
  have hp2_pow_pos : 0 < p2 ^ (a2 - 1) := Nat.pow_pos (by omega)
  have hpow_split : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
    conv_lhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ]
    ring
  have hsig_ge : (p2 + 1) * p2 ^ (a2 - 1) ≤ sigmaPE p2 a2 :=
    sigmaPE_ge_add_one_mul_pow_pred hp2 ha2
  have hS2_ge : S1 * (p2 + 1) * p2 ^ (a2 - 1) ≤ S2 := by
    calc S1 * (p2 + 1) * p2 ^ (a2 - 1) = S1 * ((p2 + 1) * p2 ^ (a2 - 1)) := by ring
      _ ≤ S1 * sigmaPE p2 a2 := Nat.mul_le_mul_left S1 hsig_ge
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have hS1_lt : S1 < D1 * p2 := by
    have hlt1 : S1 * (p2 + 1) * p2 ^ (a2 - 1) < 2 * M1 * p2 * p2 ^ (a2 - 1) := by
      have h2M2 : 2 * M2 = 2 * M1 * p2 * p2 ^ (a2 - 1) := by
        dsimp [M2]; rw [hpow_split]; ring
      exact lt_of_le_of_lt hS2_ge (h2M2 ▸ hS2def)
    have hlt2 : S1 * (p2 + 1) < 2 * M1 * p2 := Nat.lt_of_mul_lt_mul_right hlt1
    have h1 : 2 * M1 * p2 = D1 * p2 + S1 * p2 := by rw [← hD1_eq]; ring
    have h2 : S1 * (p2 + 1) = S1 * p2 + S1 := by ring
    omega
  refine ⟨hS1_lt, ?_⟩
  have hD2_le : 2 * M2 - S2 ≤ (D1 * p2 - S1) * p2 ^ (a2 - 1) := by
    have h2M2 : 2 * M2 = (D1 * p2 + S1 * p2) * p2 ^ (a2 - 1) := by
      dsimp [M2]; rw [hpow_split, ← mul_assoc, ← mul_assoc, ← hD1_eq]; ring
    have hS1p : S1 * (p2 + 1) * p2 ^ (a2 - 1) = (S1 * p2 + S1) * p2 ^ (a2 - 1) := by ring
    have hdiff : (D1 * p2 - S1) * p2 ^ (a2 - 1) + (S1 * p2 + S1) * p2 ^ (a2 - 1) =
        (D1 * p2 + S1 * p2) * p2 ^ (a2 - 1) := by
      rw [← add_mul]
      have : D1 * p2 - S1 + (S1 * p2 + S1) = D1 * p2 + S1 * p2 := by omega
      rw [this]
    omega
  have hS2_sub_ge : (S1 * (p2 + 1) - 2) * p2 ^ (a2 - 1) ≤ S2 - 2 := by
    by_cases hle : 2 ≤ S1 * (p2 + 1)
    · have h2 : 2 ≤ 2 * p2 ^ (a2 - 1) := Nat.le_mul_of_pos_right 2 hp2_pow_pos
      have hmul : (S1 * (p2 + 1) - 2) * p2 ^ (a2 - 1) + 2 * p2 ^ (a2 - 1) =
          S1 * (p2 + 1) * p2 ^ (a2 - 1) := by rw [← add_mul, Nat.sub_add_cancel hle]
      omega
    · have h0 : S1 * (p2 + 1) - 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, zero_mul]
      exact Nat.zero_le _
  have hM2_ge : M1 * p2 ≤ M2 := by
    calc M1 * p2 ≤ M1 * p2 * p2 ^ (a2 - 1) := Nat.le_mul_of_pos_right (M1 * p2) hp2_pow_pos
      _ = M2 := by dsimp [M2]; rw [hpow_split]; ring
  have hchain : M1 * p2 * (S1 * (p2 + 1) - 2) * p2 ^ (a2 - 1) <
      (D1 * p2 - S1) * LIMIT * p2 ^ (a2 - 1) := by
    calc M1 * p2 * (S1 * (p2 + 1) - 2) * p2 ^ (a2 - 1)
        = (M1 * p2) * ((S1 * (p2 + 1) - 2) * p2 ^ (a2 - 1)) := by ring
      _ ≤ M2 * (S2 - 2) := Nat.mul_le_mul hM2_ge hS2_sub_ge
      _ < (2 * M2 - S2) * LIMIT := hM2
      _ ≤ ((D1 * p2 - S1) * p2 ^ (a2 - 1)) * LIMIT := Nat.mul_le_mul_right LIMIT hD2_le
      _ = (D1 * p2 - S1) * LIMIT * p2 ^ (a2 - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hchain

private lemma bound_4_M1_S1_sq {M1 S1 D1 p2 : ℕ}
    (hS1_ge : 2 ≤ S1) (hS1_lt : S1 < D1 * p2)
    (hquad : M1 * p2 * (S1 * (p2 + 1) - 2) < (D1 * p2 - S1) * LIMIT) :
    4 * M1 * S1 ^ 2 < D1 ^ 2 * LIMIT := by
  by_cases hM1z : M1 = 0
  · subst hM1z
    have hD1pos : 0 < D1 := by
      by_contra h0
      have : D1 = 0 := by omega
      subst this; simp at hS1_lt
    simp only [mul_zero, zero_mul]
    exact Nat.mul_pos (Nat.pow_pos hD1pos) (by norm_num [LIMIT])
  have hquad_z : (M1 : ℤ) * p2 * (S1 * (p2 + 1) - 2) < (D1 * p2 - S1) * LIMIT := by
    have h1 : 2 ≤ S1 * (p2 + 1) := le_trans hS1_ge (Nat.le_mul_of_pos_right S1 (by omega))
    zify [h1, hS1_lt.le] at hquad
    exact hquad
  have hsimp : (M1 : ℤ) * S1 * (p2 : ℤ) ^ 2 + S1 * LIMIT < D1 * LIMIT * p2 := by
    have hnonneg : (0 : ℤ) ≤ (M1 : ℤ) * p2 * (S1 - 2) := by
      have : (0 : ℤ) ≤ (S1 : ℤ) - 2 := by omega
      positivity
    nlinarith
  have hsq : 0 ≤ (2 * ((M1 : ℤ) * S1) * p2 - D1 * LIMIT) ^ 2 := sq_nonneg _
  have h4MS_pos : (0 : ℤ) < 4 * (M1 : ℤ) * S1 := by
    have : (0 : ℤ) < M1 := by omega
    have : (0 : ℤ) < S1 := by omega
    positivity
  have hmul := mul_lt_mul_of_pos_left hsimp h4MS_pos
  have hexp : (D1 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 - 4 * M1 * S1 ^ 2 * LIMIT =
      (2 * ((M1 : ℤ) * S1) * p2 - D1 * LIMIT) ^ 2 +
      (4 * M1 * S1 * (D1 * LIMIT * p2) - 4 * M1 * S1 * (M1 * S1 * p2 ^ 2 + S1 * LIMIT)) := by ring
  have h4 : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 * LIMIT < (D1 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 := by
    linarith [hmul, hsq, hexp]
  have hLpos : (0 : ℤ) < (LIMIT : ℤ) := by norm_num [LIMIT]
  have hfin : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 < (D1 : ℤ) ^ 2 * (LIMIT : ℤ) := by
    have h4' : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 * LIMIT < (D1 : ℤ) ^ 2 * LIMIT * LIMIT := by
      simpa [pow_two, mul_assoc] using h4
    exact lt_of_mul_lt_mul_right h4' hLpos.le
  exact_mod_cast hfin

private lemma mod_eq_zero_a2_1_a3_1 {M1 S1 p2 p3 : ℕ}
    (hS1def : S1 < 2 * M1) (hS1_ge : 2 ≤ S1)
    (hS1_lt : S1 < (2 * M1 - S1) * p2) (hp2_lt : p2 < p3)
    (hσ : S1 * (p2 + 1) * (p3 + 1) = 2 * (M1 * p2 * p3) + 2) :
    (2 * M1 * S1 - (2 * M1 - S1) * 2) % ((2 * M1 - S1) * p2 - S1) = 0 := by
  set D1 := 2 * M1 - S1
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have hS1_lt3 : S1 < D1 * p3 := lt_of_lt_of_le hS1_lt (Nat.mul_le_mul_left D1 hp2_lt.le)
  have hsub : D1 * 2 ≤ 2 * M1 * S1 := Nat.mul_le_mul (by omega) hS1_ge
  have hfact : (D1 * p2 - S1) * (D1 * p3 - S1) = 2 * M1 * S1 - D1 * 2 := by
    have hz : (((D1 * p2 - S1) * (D1 * p3 - S1) : ℕ) : ℤ) =
        ((2 * M1 * S1 - D1 * 2 : ℕ) : ℤ) := by
      push_cast [hS1_lt.le, hS1_lt3.le, hsub]
      have hσz : (S1 : ℤ) * (p2 + 1) * (p3 + 1) = 2 * ((M1 : ℤ) * p2 * p3) + 2 := by
        exact_mod_cast hσ
      have hD1z : (D1 : ℤ) + S1 = 2 * M1 := by exact_mod_cast hD1_eq
      have hD1_sub : (D1 : ℤ) = 2 * M1 - S1 := by linarith [hD1z]
      rw [hD1_sub]
      have hkey : ((2 * (M1 : ℤ) - S1) * p2 - S1) * ((2 * M1 - S1) * p3 - S1) -
          (2 * M1 * S1 - (2 * M1 - S1) * 2) =
          (2 * M1 - S1) * (2 * ((M1 : ℤ) * p2 * p3) + 2 - S1 * (p2 + 1) * (p3 + 1)) := by ring
      rw [hσz] at hkey
      linarith
    exact_mod_cast hz
  rw [← hfact, Nat.mul_mod_right]

private lemma unique_p3_ge2 {M2 S2 p3 a3 : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 2 < S2) (hp3 : 1 < p3) (ha3 : 2 ≤ a3)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + 2) :
    p3 = S2 / (2 * M2 - S2) + 1 := by
  set D2 := 2 * M2 - S2
  have hD2pos : 0 < D2 := by omega
  have hD2_eq : D2 + S2 = 2 * M2 := by omega
  have hupper : D2 * (p3 - 1) < S2 := by
    have hlt := sigmaPE_mul_pred_lt hp3 a3
    have hab : 2 * M2 * p3 ^ a3 < S2 * sigmaPE p3 a3 := by
      have : 2 * (M2 * p3 ^ a3) = 2 * M2 * p3 ^ a3 := by ring
      omega
    have h1 : 2 * M2 * p3 ^ a3 * (p3 - 1) < S2 * p3 ^ (a3 + 1) := by
      calc 2 * M2 * p3 ^ a3 * (p3 - 1)
          < S2 * sigmaPE p3 a3 * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = S2 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < S2 * p3 ^ (a3 + 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hpow : p3 ^ (a3 + 1) = p3 * p3 ^ a3 := by rw [pow_succ]; ring
    have h2 : 2 * M2 * (p3 - 1) * p3 ^ a3 < S2 * p3 * p3 ^ a3 := by
      calc 2 * M2 * (p3 - 1) * p3 ^ a3 = 2 * M2 * p3 ^ a3 * (p3 - 1) := by ring
        _ < S2 * (p3 * p3 ^ a3) := hpow ▸ h1
        _ = S2 * p3 * p3 ^ a3 := by ring
    have h3 : 2 * M2 * (p3 - 1) < S2 * p3 := Nat.lt_of_mul_lt_mul_right h2
    have h4 : (D2 + S2) * (p3 - 1) = D2 * (p3 - 1) + S2 * (p3 - 1) := add_mul D2 S2 (p3 - 1)
    have h5 : S2 * (p3 - 1) + S2 = S2 * p3 := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p3)]
    rw [← hD2_eq] at h3
    omega
  have hlower : S2 < D2 * p3 := by
    have hge : 1 + p3 ^ (a3 - 1) + p3 ^ a3 ≤ sigmaPE p3 a3 := by
      cases a3 with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m =>
          simp only [sigmaPE, show m + 1 + 1 - 1 = m + 1 by omega]
          have hpos : 1 ≤ sigmaPE p3 m := sigmaPE_pos p3 m
          omega
    have h1 : S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3) ≤ 2 * M2 * p3 ^ a3 + 2 := by
      calc S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3)
          ≤ S2 * sigmaPE p3 a3 := Nat.mul_le_mul_left S2 hge
        _ = 2 * M2 * p3 ^ a3 + 2 := by rw [hσ]; ring
    by_contra hle
    have hDp : D2 * p3 ≤ S2 := Nat.le_of_not_lt hle
    have hpow : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
      conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ]
      ring
    have h2 : D2 * p3 ^ a3 ≤ S2 * p3 ^ (a3 - 1) := by
      calc D2 * p3 ^ a3 = (D2 * p3) * p3 ^ (a3 - 1) := by rw [hpow]; ring
        _ ≤ S2 * p3 ^ (a3 - 1) := Nat.mul_le_mul_right _ hDp
    have h3 : 2 * M2 * p3 ^ a3 = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
      rw [← add_mul, hD2_eq]
    have h4 : S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3) = S2 + S2 * p3 ^ (a3 - 1) + S2 * p3 ^ a3 := by ring
    omega
  have hdiv1 : S2 / D2 < p3 := (Nat.div_lt_iff_lt_mul hD2pos).mpr (by rw [mul_comm]; exact hlower)
  have hdiv2 : p3 - 1 ≤ S2 / D2 := (Nat.le_div_iff_mul_le hD2pos).mpr (by rw [mul_comm]; exact hupper.le)
  omega

/- ### Part 4: Zero-`Nat.sqrt`, `gcd = 1`, `mod 3`-pruned finite elimination certificate -/

private def notDiv43 (n : ℕ) : Bool :=
  n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 &&
  n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0 &&
  n % 37 != 0 && n % 41 != 0 && n % 43 != 0

private lemma notDiv43_of_prime_ge47 {p : ℕ} (hp : p.Prime) (hge : 47 ≤ p) :
    notDiv43 p = true := by
  have hnd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt hmod => by
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [notDiv43, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hnd 3 (by decide) (by omega)
  · exact hnd 5 (by decide) (by omega)
  · exact hnd 7 (by decide) (by omega)
  · exact hnd 11 (by decide) (by omega)
  · exact hnd 13 (by decide) (by omega)
  · exact hnd 17 (by decide) (by omega)
  · exact hnd 19 (by decide) (by omega)
  · exact hnd 23 (by decide) (by omega)
  · exact hnd 29 (by decide) (by omega)
  · exact hnd 31 (by decide) (by omega)
  · exact hnd 37 (by decide) (by omega)
  · exact hnd 41 (by decide) (by omega)
  · exact hnd 43 (by decide) (by omega)

private def checkA3Ge2Loop (M2 S2 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M2 * pe)
  | f + 1, pe, se =>
    if LIMIT ≤ M2 * pe then true
    else if S2 * se == 2 * (M2 * pe) + 2 then false
    else checkA3Ge2Loop M2 S2 p3 f (pe * p3) (se * p3 + 1)

private lemma checkA3Ge2Loop_sound {M2 S2 p3 : ℕ} (hp3 : 0 < p3) :
    ∀ {f k : ℕ},
      checkA3Ge2Loop M2 S2 p3 f (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ {a3 : ℕ}, k ≤ a3 → M2 * p3 ^ a3 < LIMIT →
        S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + 2 → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a3 hka hnlt _
    simp only [checkA3Ge2Loop, decide_eq_true_eq] at hchk
    have hle : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3 hka
    have := Nat.mul_le_mul_left M2 hle
    omega
  | succ f ih =>
    intro k hchk a3 hka hnlt hσ
    simp only [checkA3Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M2 * p3 ^ k
    · have hle : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3 hka
      have := Nat.mul_le_mul_left M2 hle
      omega
    rw [if_neg hlim] at hchk
    by_cases hhit : (S2 * sigmaPE p3 k == 2 * (M2 * p3 ^ k) + 2) = true
    · rw [if_pos hhit] at hchk; cases hchk
    rw [if_neg hhit] at hchk
    by_cases heq : a3 = k
    · subst heq
      exact hhit (beq_iff_eq.mpr hσ)
    · have hstep_pe : p3 ^ k * p3 = p3 ^ (k + 1) := (pow_succ p3 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hchk
      exact ih hchk (by omega : k + 1 ≤ a3) hnlt hσ

private def checkA3Ge2 (M2 S2 D2 p2 : ℕ) : Bool :=
  let p3 := S2 / D2 + 1
  if p3 < p2 + 2 || LIMIT ≤ M2 * p3 * p3 || !notDiv43 p3 then true
  else checkA3Ge2Loop M2 S2 p3 8 (p3 * p3) (p3 * p3 + p3 + 1)

private lemma checkA3Ge2_sound {M2 S2 p2 p3 a3 : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 2 < S2) (hp3 : p3.Prime)
    (hp2_ge : 47 ≤ p2) (hp2_lt : p2 + 2 ≤ p3) (ha3 : 2 ≤ a3)
    (hnlt : M2 * p3 ^ a3 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + 2)
    (hchk : checkA3Ge2 M2 S2 (2 * M2 - S2) p2 = true) : False := by
  have hp3_eq : p3 = S2 / (2 * M2 - S2) + 1 :=
    unique_p3_ge2 hS2def hS2_gt hp3.one_lt ha3 hσ
  have hnot43 : notDiv43 p3 = true := notDiv43_of_prime_ge47 hp3 (by omega)
  have hsq_lt : M2 * p3 * p3 < LIMIT := by
    have hpow : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3
    calc M2 * p3 * p3 = M2 * p3 ^ 2 := by ring
      _ ≤ M2 * p3 ^ a3 := Nat.mul_le_mul_left M2 hpow
      _ < LIMIT := hnlt
  simp only [checkA3Ge2, ← hp3_eq] at hchk
  have hnskip : ¬ (decide (p3 < p2 + 2) || decide (LIMIT ≤ M2 * p3 * p3) || !notDiv43 p3) = true := by
    simp only [hnot43, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hnskip] at hchk
  have hse : p3 * p3 + p3 + 1 = sigmaPE p3 2 := by simp [sigmaPE]; ring
  have hpe : p3 * p3 = p3 ^ 2 := by ring
  rw [hse, hpe] at hchk
  exact checkA3Ge2Loop_sound hp3.pos hchk ha3 hnlt hσ

private def checkA3Eq1 (M2 S2 D2 p2 : ℕ) : Bool :=
  if S2 ≤ 2 || (S2 - 2) % D2 != 0 then true
  else
    let p3 := (S2 - 2) / D2
    p3 < p2 + 2 || LIMIT ≤ M2 * p3 || !notDiv43 p3

private lemma checkA3Eq1_sound {M2 S2 p2 p3 : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 2 < S2) (hp3 : p3.Prime)
    (hp2_ge : 47 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hnlt : M2 * p3 < LIMIT)
    (hσ : S2 * (p3 + 1) = 2 * (M2 * p3) + 2)
    (hchk : checkA3Eq1 M2 S2 (2 * M2 - S2) p2 = true) : False := by
  set D2 := 2 * M2 - S2
  have hD2pos : 0 < D2 := by omega
  have hD2_eq : D2 * p3 = S2 - 2 := by
    have h1 : D2 * p3 + S2 * p3 = 2 * M2 * p3 := by
      rw [← add_mul, show D2 + S2 = 2 * M2 by omega]
    have h2 : S2 * (p3 + 1) = S2 * p3 + S2 := by ring
    have h3 : 2 * (M2 * p3) = 2 * M2 * p3 := by ring
    omega
  have hmod : (S2 - 2) % D2 = 0 := by rw [← hD2_eq, Nat.mul_mod_right]
  have hdiv : (S2 - 2) / D2 = p3 := by rw [← hD2_eq, Nat.mul_div_cancel_left p3 hD2pos]
  have hnot43 : notDiv43 p3 = true := notDiv43_of_prime_ge47 hp3 (by omega)
  simp only [checkA3Eq1] at hchk
  have hnskip : ¬ (decide (S2 ≤ 2) || (S2 - 2) % D2 != 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, hmod]
    omega
  rw [if_neg hnskip, hdiv] at hchk
  simp only [hnot43, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hchk
  omega

private def checkA2Ge2Loop (M1 S1 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe2, _ => decide (LIMIT ≤ M1 * pe2 * (p2 + 2))
  | f + 1, pe2, se2 =>
    let M2 := M1 * pe2
    if LIMIT ≤ M2 * (p2 + 2) then true
    else
      let S2 := S1 * se2
      if 2 * M2 ≤ S2 then true
      else
        let ok :=
          if Nat.gcd M2 S2 != 1 then true
          else
            let D2 := 2 * M2 - S2
            checkA3Eq1 M2 S2 D2 p2 && checkA3Ge2 M2 S2 D2 p2
        ok && checkA2Ge2Loop M1 S1 p2 f (pe2 * p2) (se2 * p2 + 1)

private lemma checkA2Ge2Loop_sound {M1 S1 p2 : ℕ}
    (hM1_odd : Odd M1) (hS1_gt : 2 < S1) (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp2_ge : 47 ≤ p2) :
    ∀ {f k : ℕ},
      checkA2Ge2Loop M1 S1 p2 f (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ {a2 p3 a3 : ℕ}, k ≤ a2 → p3.Prime → p2 + 2 ≤ p3 → 1 ≤ a3 →
        S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2) →
        M1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
        S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + 2 → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a2 p3 a3 hka hp3 hp23 ha3 _ hnlt _
    simp only [checkA2Ge2Loop, decide_eq_true_eq] at hchk
    have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
    have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
    have hle : M1 * p2 ^ k * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge
    omega
  | succ f ih =>
    intro k hchk a2 p3 a3 hka hp3 hp23 ha3 hS2def hnlt hσ
    simp only [checkA2Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M1 * p2 ^ k * (p2 + 2)
    · have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
      have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
      have hle : M1 * p2 ^ k * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge
      omega
    rw [if_neg hlim] at hchk
    by_cases hdef : 2 * (M1 * p2 ^ k) ≤ S1 * sigmaPE p2 k
    · have hratio : sigmaPE p2 k * p2 ^ a2 ≤ sigmaPE p2 a2 * p2 ^ k :=
        sigmaPE_ratio_mono hp2.one_lt hka
      have h1 : 2 * (M1 * p2 ^ a2) * p2 ^ k ≤ S1 * sigmaPE p2 a2 * p2 ^ k := by
        calc 2 * (M1 * p2 ^ a2) * p2 ^ k
            = (2 * (M1 * p2 ^ k)) * p2 ^ a2 := by ring
          _ ≤ (S1 * sigmaPE p2 k) * p2 ^ a2 := Nat.mul_le_mul_right _ hdef
          _ = S1 * (sigmaPE p2 k * p2 ^ a2) := by ring
          _ ≤ S1 * (sigmaPE p2 a2 * p2 ^ k) := Nat.mul_le_mul_left S1 hratio
          _ = S1 * sigmaPE p2 a2 * p2 ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp2.pos)
      omega
    rw [if_neg hdef] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases heq : a2 = k
    · subst heq
      set M2 := M1 * p2 ^ a2
      set S2 := S1 * sigmaPE p2 a2
      have hM2_odd : Odd M2 := hM1_odd.mul hp2_odd.pow
      have hgcd : Nat.gcd M2 S2 = 1 :=
        gcd_eq_one_of_odd_delta2 (dvd_mul_right M2 (p3 ^ a3)) (dvd_mul_right S2 (sigmaPE p3 a3))
          hM2_odd hσ
      have hne1 : (Nat.gcd M2 S2 != 1) = false := by simp [hgcd]
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hS2_gt : 2 < S2 := lt_of_lt_of_le hS1_gt
        (Nat.le_mul_of_pos_right S1 (sigmaPE_pos p2 a2))
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        rw [pow_one] at hnlt
        rw [pow_one, sigmaPE_one] at hσ
        exact checkA3Eq1_sound hS2def hS2_gt hp3 hp2_ge hp23 hnlt hσ hok.1
      · exact checkA3Ge2_sound hS2def hS2_gt hp3 hp2_ge hp23 (by omega) hnlt hσ hok.2
    · have hstep_pe : p2 ^ k * p2 = p2 ^ (k + 1) := (pow_succ p2 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a2) hp3 hp23 ha3 hS2def hnlt hσ

private def checkP2Body (M1 S1 D1 : ℕ) (forbid11 : Bool) (p2 d : ℕ) : Bool :=
  if !notDiv43 p2 then true
  else
    let ok1 :=
      if (p2 + 1) % 3 == 0 || (p2 + 1) % 5 == 0 then true
      else
        let M2 := M1 * p2
        let S2 := S1 * (p2 + 1)
        if Nat.gcd M2 S2 != 1 then true
        else
          (forbid11 || (2 * M1 * S1 - D1 * 2) % d != 0) &&
            (if LIMIT ≤ M2 * p2 * p2 then true else checkA3Ge2 M2 S2 d p2)
    ok1 && (if LIMIT ≤ M1 * p2 * p2 * (p2 + 2) then true
      else checkA2Ge2Loop M1 S1 p2 10 (p2 * p2) (p2 * p2 + p2 + 1))

private lemma checkP2Body_sound {M1 S1 p2 a2 p3 a3 : ℕ}
    (hM1_odd : Odd M1) (h3M1 : 3 ∣ M1) (h5M1 : 5 ∣ M1)
    (hS1def : S1 < 2 * M1) (hS1_gt : 2 < S1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp2_ge : 47 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hS1_lt : S1 < (2 * M1 - S1) * p2)
    (hS2def : S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hnlt : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + 2)
    (hchk : checkP2Body M1 S1 (2 * M1 - S1) (S1 % 3 == 1) p2 ((2 * M1 - S1) * p2 - S1) = true) :
    False := by
  have hnot43 : notDiv43 p2 = true := notDiv43_of_prime_ge47 hp2 hp2_ge
  simp only [checkP2Body, hnot43, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hge2⟩
  set D1 := 2 * M1 - S1
  set d := D1 * p2 - S1
  by_cases ha2_1 : a2 = 1
  · subst ha2_1
    rw [pow_one] at hnlt
    rw [pow_one, sigmaPE_one] at hS2def hσ
    set M2 := M1 * p2
    set S2 := S1 * (p2 + 1)
    have hM2_odd : Odd M2 := hM1_odd.mul hp2_odd
    have hgcd : Nat.gcd M2 S2 = 1 :=
      gcd_eq_one_of_odd_delta2 (dvd_mul_right M2 (p3 ^ a3)) (dvd_mul_right S2 (sigmaPE p3 a3))
        hM2_odd hσ
    have hnd3 : (p2 + 1) % 3 ≠ 0 := fun h3 => by
      have hd3 : 3 ∣ Nat.gcd M2 S2 :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left h3M1 p2)
          (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) S1)
      rw [hgcd] at hd3
      exact absurd (Nat.le_of_dvd (by norm_num) hd3) (by omega)
    have hnd5 : (p2 + 1) % 5 ≠ 0 := fun h5 => by
      have hd5 : 5 ∣ Nat.gcd M2 S2 :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left h5M1 p2)
          (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h5) S1)
      rw [hgcd] at hd5
      exact absurd (Nat.le_of_dvd (by norm_num) hd5) (by omega)
    have hnskip35 : ¬ (((p2 + 1) % 3 == 0 || (p2 + 1) % 5 == 0) = true) := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      omega
    rw [if_neg hnskip35] at hok1
    have hne1 : (Nat.gcd M2 S2 != 1) = false := by simp [hgcd]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok1
    rcases hok1 with ⟨hmod, ha3ge2⟩
    by_cases ha3_1 : a3 = 1
    · subst ha3_1
      rw [pow_one, sigmaPE_one] at hσ
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hmod
      rcases hmod with hS1m | hne0
      · have hp2_nd3 : p2 % 3 ≠ 0 := fun h => by
          rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
        have hp3_nd3 : p3 % 3 ≠ 0 := fun h => by
          rcases hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
        exact forbid11_contra h3M1 hS1m hp2_nd3 hp3_nd3 hσ
      · exact hne0 (mod_eq_zero_a2_1_a3_1 hS1def hS1_gt.le hS1_lt (by omega) hσ)
    · have hcube : M2 * p2 * p2 < LIMIT := by
        have hp3_sq : p2 * p2 ≤ p3 ^ a3 := by
          calc p2 * p2 = p2 ^ 2 := by ring
            _ ≤ p3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos (by omega)
        calc M2 * p2 * p2 = M2 * (p2 * p2) := by ring
          _ ≤ M2 * p3 ^ a3 := Nat.mul_le_mul_left M2 hp3_sq
          _ < LIMIT := hnlt
      rw [if_neg (by omega : ¬ LIMIT ≤ M2 * p2 * p2)] at ha3ge2
      have hS2_gt : 2 < S2 := lt_of_lt_of_le hS1_gt (Nat.le_mul_of_pos_right S1 (by omega))
      have hd_eq : 2 * M2 - S2 = d := by
        have hD1_eq : D1 + S1 = 2 * M1 := by omega
        have h1 : 2 * M2 = D1 * p2 + S1 * p2 := by dsimp [M2]; rw [← mul_assoc, ← hD1_eq]; ring
        have h2 : S2 = S1 * p2 + S1 := by dsimp [S2]; ring
        dsimp [d]; omega
      rw [← hd_eq] at ha3ge2
      exact checkA3Ge2_sound hS2def hS2_gt hp3 hp2_ge hp23 (by omega) hnlt hσ ha3ge2
  · have hcube : M1 * p2 * p2 * (p2 + 2) < LIMIT := by
      have hp2_sq : p2 ^ 2 ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos (by omega)
      have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
      calc M1 * p2 * p2 * (p2 + 2) = M1 * p2 ^ 2 * (p2 + 2) := by ring
        _ ≤ M1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_sq) hp3_ge
        _ < LIMIT := hnlt
    rw [if_neg (by omega : ¬ LIMIT ≤ M1 * p2 * p2 * (p2 + 2))] at hge2
    have hse : p2 * p2 + p2 + 1 = sigmaPE p2 2 := by simp [sigmaPE]; ring
    have hpe : p2 * p2 = p2 ^ 2 := by ring
    rw [hse, hpe] at hge2
    exact checkA2Ge2Loop_sound hM1_odd hS1_gt hp2 hp2_odd hp2_ge hge2 (by omega : 2 ≤ a2) hp3
      hp23 ha3 hS2def hnlt hσ

private def p2LimHit (M1 : ℕ) (forbid11 : Bool) (p2 : ℕ) : Bool :=
  if forbid11 then decide (LIMIT ≤ M1 * p2 * p2 * (p2 + 2))
  else decide (LIMIT ≤ M1 * p2 * (p2 + 2))

private lemma p2LimHit_mono {M1 : ℕ} {forbid11 : Bool} {p q : ℕ} (hle : p ≤ q)
    (h : p2LimHit M1 forbid11 p = true) : p2LimHit M1 forbid11 q = true := by
  cases forbid11 <;> simp only [p2LimHit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
  · have h1 : M1 * p * (p + 2) ≤ M1 * q * (q + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 hle) (by omega)
    omega
  · have h1 : M1 * p * p * (p + 2) ≤ M1 * q * q * (q + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hle) hle) (by omega)
    omega

private def checkP2Linear (M1 S1 D1 stepD : ℕ) (forbid11 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p2, d =>
    if p2LimHit M1 forbid11 p2 then true
    else checkP2Body M1 S1 D1 forbid11 p2 d &&
      checkP2Linear M1 S1 D1 stepD forbid11 f (p2 + 2) (d + stepD)

private lemma checkP2Linear_sound {M1 S1 D1 : ℕ} {forbid11 : Bool} :
    ∀ {f p20 d0 k : ℕ},
      checkP2Linear M1 S1 D1 (2 * D1) forbid11 f p20 d0 = true →
      k < f →
      p2LimHit M1 forbid11 (p20 + 2 * k) = false →
      checkP2Body M1 S1 D1 forbid11 (p20 + 2 * k) (d0 + 2 * D1 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ _ hk _; omega
  | succ f ih =>
    intro p20 d0 k hchk hk hlt
    simp only [checkP2Linear] at hchk
    by_cases hlim : p2LimHit M1 forbid11 p20 = true
    · have := p2LimHit_mono (by omega : p20 ≤ p20 + 2 * k) hlim
      rw [this] at hlt; cases hlt
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p20 + 2 + 2 * k' = p20 + 2 * (k' + 1) := by ring
      have hd : d0 + 2 * D1 + 2 * D1 * k' = d0 + 2 * D1 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkP2Tree (M1 S1 D1 stepD : ℕ) (forbid11 : Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, len, p2, d => checkP2Linear M1 S1 D1 stepD forbid11 len p2 d
  | depth + 1, len, p2, d =>
    if p2LimHit M1 forbid11 p2 then true
    else if len ≤ 64 then checkP2Linear M1 S1 D1 stepD forbid11 len p2 d
    else
      let half := len / 2
      checkP2Tree M1 S1 D1 stepD forbid11 depth half p2 d &&
        checkP2Tree M1 S1 D1 stepD forbid11 depth (len - half) (p2 + 2 * half) (d + stepD * half)

private lemma checkP2Tree_sound {M1 S1 D1 : ℕ} {forbid11 : Bool} :
    ∀ {depth len p20 d0 k : ℕ},
      checkP2Tree M1 S1 D1 (2 * D1) forbid11 depth len p20 d0 = true →
      k < len →
      p2LimHit M1 forbid11 (p20 + 2 * k) = false →
      checkP2Body M1 S1 D1 forbid11 (p20 + 2 * k) (d0 + 2 * D1 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p20 d0 k hchk hk hlt
    exact checkP2Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p20 d0 k hchk hk hlt
    simp only [checkP2Tree] at hchk
    by_cases hlim : p2LimHit M1 forbid11 p20 = true
    · have := p2LimHit_mono (by omega : p20 ≤ p20 + 2 * k) hlim
      rw [this] at hlt; cases hlt
    rw [if_neg hlim] at hchk
    by_cases hle64 : len ≤ 64
    · rw [if_pos hle64] at hchk
      exact checkP2Linear_sound hchk hk hlt
    rw [if_neg hle64, Bool.and_eq_true] at hchk
    set half := len / 2
    by_cases hkh : k < half
    · exact ih hchk.1 hkh hlt
    · have hp : p20 + 2 * half + 2 * (k - half) = p20 + 2 * k := by omega
      have hd : d0 + 2 * D1 * half + 2 * D1 * (k - half) = d0 + 2 * D1 * k := by
        rw [add_assoc, ← mul_add, Nat.add_sub_cancel' (by omega)]
      have hih := ih hchk.2 (by omega : k - half < len - half) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkA1Loop (M S p1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe1, _ => decide (LIMIT ≤ M * pe1 * (p1 + 2) * (p1 + 4))
  | f + 1, pe1, se1 =>
    let M1 := M * pe1
    if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := S * se1
      if 2 * M1 ≤ S1 then true
      else
        let ok :=
          if Nat.gcd M1 S1 != 1 then true
          else
            let D1 := 2 * M1 - S1
            if D1 * D1 * LIMIT ≤ 4 * M1 * S1 * S1 then true
            else
              let loRaw := max (p1 + 2) (S1 / D1 + 1)
              let p2Start := if loRaw % 2 == 0 then loRaw + 1 else loRaw
              let p2Hi := (4 * M1) / D1
              let forbid11 := S1 % 3 == 1
              if p2Hi < p2Start then true
              else
                let len := (p2Hi - p2Start) / 2 + 1
                checkP2Tree M1 S1 D1 (2 * D1) forbid11 12 len p2Start (D1 * p2Start - S1)
        ok && checkA1Loop M S p1 f (pe1 * p1) (se1 * p1 + 1)

private lemma checkA1Loop_sound {M S p1 : ℕ}
    (hMpos : 0 < M) (hModd : Odd M) (h3M : 3 ∣ M) (h5M : 5 ∣ M) (hS_gt : 2 < S)
    (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 47 ≤ p1) :
    ∀ {f k : ℕ},
      checkA1Loop M S p1 f (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ {a1 p2 a2 p3 a3 : ℕ}, k ≤ a1 →
        p2.Prime → Odd p2 → p1 + 2 ≤ p2 → 1 ≤ a2 →
        p3.Prime → p2 + 2 ≤ p3 → 1 ≤ a3 →
        S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2) →
        M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
          2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 2 → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a1 p2 a2 p3 a3 hka hp2 _ hp12 ha2 hp3 hp23 ha3 _ _ hnlt _
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
    have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
    have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge
    omega
  | succ f ih =>
    intro k hchk a1 p2 a2 p3 a3 hka hp2 hp2_odd hp12 ha2 hp3 hp23 ha3 hS1def hS2def hnlt hσ
    simp only [checkA1Loop] at hchk
    by_cases hlim : LIMIT ≤ M * p1 ^ k * (p1 + 2) * (p1 + 4)
    · have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
      have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
      have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
      have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge
      omega
    rw [if_neg hlim] at hchk
    by_cases hdef : 2 * (M * p1 ^ k) ≤ S * sigmaPE p1 k
    · have hratio : sigmaPE p1 k * p1 ^ a1 ≤ sigmaPE p1 a1 * p1 ^ k :=
        sigmaPE_ratio_mono hp1.one_lt hka
      have h1 : 2 * (M * p1 ^ a1) * p1 ^ k ≤ S * sigmaPE p1 a1 * p1 ^ k := by
        calc 2 * (M * p1 ^ a1) * p1 ^ k
            = (2 * (M * p1 ^ k)) * p1 ^ a1 := by ring
          _ ≤ (S * sigmaPE p1 k) * p1 ^ a1 := Nat.mul_le_mul_right _ hdef
          _ = S * (sigmaPE p1 k * p1 ^ a1) := by ring
          _ ≤ S * (sigmaPE p1 a1 * p1 ^ k) := Nat.mul_le_mul_left S hratio
          _ = S * sigmaPE p1 a1 * p1 ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp1.pos)
      omega
    rw [if_neg hdef] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases heq : a1 = k
    · subst heq
      set M1 := M * p1 ^ a1
      set S1 := S * sigmaPE p1 a1
      set D1 := 2 * M1 - S1
      have hM1pos : 0 < M1 := Nat.mul_pos hMpos (Nat.pow_pos hp1.pos)
      have hM1odd : Odd M1 := hModd.mul hp1_odd.pow
      have h3M1 : 3 ∣ M1 := dvd_mul_of_dvd_left h3M _
      have h5M1 : 5 ∣ M1 := dvd_mul_of_dvd_left h5M _
      have hS1_gt : 2 < S1 := lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right S (sigmaPE_pos p1 a1))
      have hM1_dvd : M1 ∣ M1 * p2 ^ a2 * p3 ^ a3 := dvd_mul_of_dvd_left (dvd_mul_right M1 _) _
      have hS1_dvd : S1 ∣ S1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
        dvd_mul_of_dvd_left (dvd_mul_right S1 _) _
      have hgcd : Nat.gcd M1 S1 = 1 := gcd_eq_one_of_odd_delta2 hM1_dvd hS1_dvd hM1odd hσ
      have hne1 : (Nat.gcd M1 S1 != 1) = false := by simp [hgcd]
      simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hS1_lt, hquad⟩ := bound_p2_quad hM1pos hp2.one_lt ha2 ha3 hS1def hS2def hnlt hσ
      have h4sq := bound_4_M1_S1_sq hS1_gt.le hS1_lt hquad
      have h4sq' : 4 * M1 * S1 * S1 < D1 * D1 * LIMIT := by
        simpa [pow_two, mul_assoc] using h4sq
      rw [if_neg (by omega : ¬ D1 * D1 * LIMIT ≤ 4 * M1 * S1 * S1)] at hok
      have hD1pos : 0 < D1 := by omega
      have hab_n : 2 * (M1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_cap : D1 * p2 < 4 * M1 :=
        p2_cap_of_abundant (by omega) hS1def hp2.one_lt (by omega) hab_n
      have hp2_le_hi : p2 ≤ (4 * M1) / D1 :=
        (Nat.le_div_iff_mul_le hD1pos).mpr (by rw [mul_comm]; exact hp2_cap.le)
      have hp2_ge_div : S1 / D1 + 1 ≤ p2 := by
        have hlt : S1 / D1 < p2 := (Nat.div_lt_iff_lt_mul hD1pos).mpr (by rw [mul_comm]; exact hS1_lt)
        omega
      set loRaw := max (p1 + 2) (S1 / D1 + 1)
      set p2Start := if loRaw % 2 == 0 then loRaw + 1 else loRaw
      have hp2_odd_mod : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
      have hp2Start_odd : p2Start % 2 = 1 := by
        dsimp [p2Start]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
      have hp2_ge_start : p2Start ≤ p2 := by
        have hlo : loRaw ≤ p2 := max_le hp12 hp2_ge_div
        dsimp [p2Start]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
      rw [if_neg (by omega : ¬ (4 * M1) / D1 < p2Start)] at hok
      set idx := (p2 - p2Start) / 2
      have hp2_eq : p2Start + 2 * idx = p2 := by omega
      have hidx_lt : idx < ((4 * M1) / D1 - p2Start) / 2 + 1 := by omega
      have hS1_lt_start : S1 < D1 * p2Start := by
        have hge : S1 / D1 + 1 ≤ p2Start := by
          have : S1 / D1 + 1 ≤ loRaw := le_max_right _ _
          dsimp [p2Start]; split_ifs <;> omega
        have h1 : S1 < D1 * (S1 / D1 + 1) := by
          have := Nat.div_add_mod S1 D1
          have := Nat.mod_lt S1 hD1pos
          rw [mul_add_one]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left D1 hge)
      have hd_eq : D1 * p2Start - S1 + 2 * D1 * idx = D1 * p2 - S1 := by
        have hmul : D1 * p2 = D1 * p2Start + 2 * D1 * idx := by rw [← hp2_eq]; ring
        omega
      have hlim_false : p2LimHit M1 (S1 % 3 == 1) (p2Start + 2 * idx) = false := by
        rw [hp2_eq]
        by_cases hf11 : (S1 % 3 == 1) = true
        · simp only [p2LimHit, hf11, ↓reduceIte, decide_eq_false_iff_not, not_le]
          have hS1m : S1 % 3 = 1 := beq_iff_eq.mp hf11
          have hge2_either : 2 ≤ a2 ∨ 2 ≤ a3 := by
            by_contra hboth
            have ha2_1 : a2 = 1 := by omega
            have ha3_1 : a3 = 1 := by omega
            subst ha2_1; subst ha3_1
            rw [pow_one, pow_one, sigmaPE_one, sigmaPE_one] at hσ
            have hp2_nd3 : p2 % 3 ≠ 0 := fun h => by
              rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
            have hp3_nd3 : p3 % 3 ≠ 0 := fun h => by
              rcases hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
            exact forbid11_contra h3M1 hS1m hp2_nd3 hp3_nd3 hσ
          rcases hge2_either with ha2_2 | ha3_2
          · have hp2_sq : p2 ^ 2 ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos ha2_2
            have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
            calc M1 * p2 * p2 * (p2 + 2) = M1 * p2 ^ 2 * (p2 + 2) := by ring
              _ ≤ M1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_sq) hp3_ge
              _ < LIMIT := hnlt
          · have hp2_ge1 : p2 ≤ p2 ^ a2 := base_le_pow hp2.pos ha2
            have hp3_sq : p2 * (p2 + 2) ≤ p3 ^ a3 := by
              calc p2 * (p2 + 2) ≤ (p2 + 2) * (p2 + 2) := Nat.mul_le_mul_right _ (by omega)
                _ = (p2 + 2) ^ 2 := by ring
                _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp23 2
                _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3_2
            calc M1 * p2 * p2 * (p2 + 2) = M1 * p2 * (p2 * (p2 + 2)) := by ring
              _ ≤ M1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_ge1) hp3_sq
              _ < LIMIT := hnlt
        · have hf11' : (S1 % 3 == 1) = false := Bool.eq_false_iff.mpr hf11
          simp only [p2LimHit, hf11', Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_le]
          have hp2_ge1 : p2 ≤ p2 ^ a2 := base_le_pow hp2.pos ha2
          have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
          calc M1 * p2 * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_ge1) hp3_ge
            _ < LIMIT := hnlt
      have hbody := checkP2Tree_sound hok hidx_lt hlim_false
      rw [hp2_eq, hd_eq] at hbody
      exact checkP2Body_sound hM1odd h3M1 h5M1 hS1def hS1_gt hp2 hp2_odd (by omega) ha2 hp3 hp23 ha3
        hS1_lt hS2def hnlt hσ hbody
    · have hstep_pe : p1 ^ k * p1 = p1 ^ (k + 1) := (pow_succ p1 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a1) hp2 hp2_odd hp12 ha2 hp3 hp23 ha3 hS1def hS2def hnlt hσ

private def checkP1Body (M S p1 : ℕ) : Bool :=
  if !notDiv43 p1 then true
  else checkA1Loop M S p1 10 p1 (p1 + 1)

private def checkP1Linear (M S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, p1 =>
    if LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4) then true
    else checkP1Body M S p1 && checkP1Linear M S f (p1 + 2)

private lemma checkP1Linear_sound {M S : ℕ} :
    ∀ {f p10 k : ℕ},
      checkP1Linear M S f p10 = true →
      k < f →
      M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) < LIMIT →
      checkP1Body M S (p10 + 2 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ hk _; omega
  | succ f ih =>
    intro p10 k hchk hk hlt
    simp only [checkP1Linear] at hchk
    by_cases hlim : LIMIT ≤ M * p10 * (p10 + 2) * (p10 + 4)
    · have hle : M * p10 * (p10 + 2) * (p10 + 4) ≤
          M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega)) (by omega)) (by omega)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p10 + 2 + 2 * k' = p10 + 2 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp] at hih

private def checkP1Tree (M S : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, len, p1 => checkP1Linear M S len p1
  | depth + 1, len, p1 =>
    if LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4) then true
    else if len ≤ 64 then checkP1Linear M S len p1
    else
      let half := len / 2
      checkP1Tree M S depth half p1 && checkP1Tree M S depth (len - half) (p1 + 2 * half)

private lemma checkP1Tree_sound {M S : ℕ} :
    ∀ {depth len p10 k : ℕ},
      checkP1Tree M S depth len p10 = true →
      k < len →
      M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) < LIMIT →
      checkP1Body M S (p10 + 2 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p10 k hchk hk hlt
    exact checkP1Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p10 k hchk hk hlt
    simp only [checkP1Tree] at hchk
    by_cases hlim : LIMIT ≤ M * p10 * (p10 + 2) * (p10 + 4)
    · have hle : M * p10 * (p10 + 2) * (p10 + 4) ≤
          M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega)) (by omega)) (by omega)
      omega
    rw [if_neg hlim] at hchk
    by_cases hle64 : len ≤ 64
    · rw [if_pos hle64] at hchk
      exact checkP1Linear_sound hchk hk hlt
    rw [if_neg hle64, Bool.and_eq_true] at hchk
    set half := len / 2
    by_cases hkh : k < half
    · exact ih hchk.1 hkh hlt
    · have hp : p10 + 2 * half + 2 * (k - half) = p10 + 2 * k := by omega
      have hih := ih hchk.2 (by omega : k - half < len - half) (by rw [hp]; exact hlt)
      rwa [hp] at hih

private def checkPrefixBody (M S : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else if Nat.gcd M S != 1 then true
  else
    let D := 2 * M - S
    let p1Hi := (6 * M) / D
    if p1Hi < 47 then true
    else
      let len := (p1Hi - 47) / 2 + 1
      checkP1Tree M S 12 len 47

private lemma checkPrefixBody_sound {M S p1 a1 p2 a2 p3 a3 : ℕ}
    (hMpos : 0 < M) (hModd : Odd M) (h3M : 3 ∣ M) (h5M : 5 ∣ M)
    (hS_gt : 2 < S) (hMdef : S < 2 * M)
    (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 47 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hS1def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hS2def : S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnlt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 2)
    (hchk : checkPrefixBody M S = true) : False := by
  have hM_dvd : M ∣ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _
  have hS_dvd : S ∣ S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right S _) _) _
  have hgcd : Nat.gcd M S = 1 := gcd_eq_one_of_odd_delta2 hM_dvd hS_dvd hModd hσ
  have hne1 : (Nat.gcd M S != 1) = false := by simp [hgcd]
  simp only [checkPrefixBody, if_neg (by omega : ¬ 2 * M ≤ S),
    hne1, Bool.false_eq_true, ↓reduceIte] at hchk
  set D := 2 * M - S
  have hDpos : 0 < D := by omega
  have hab_n : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
  have hp1_cap : D * p1 < 6 * M :=
    p1_cap_of_abundant (by omega) hMdef hp1.one_lt (by omega) (by omega) hab_n
  have hp1_le_hi : p1 ≤ (6 * M) / D :=
    (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hp1_cap.le)
  rw [if_neg (by omega : ¬ (6 * M) / D < 47)] at hchk
  have hp1_odd_mod : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
  set idx := (p1 - 47) / 2
  have hp1_eq : 47 + 2 * idx = p1 := by omega
  have hidx_lt : idx < ((6 * M) / D - 47) / 2 + 1 := by omega
  have hp1_lim : M * (47 + 2 * idx) * (47 + 2 * idx + 2) * (47 + 2 * idx + 4) < LIMIT := by
    rw [hp1_eq]
    have h1 : p1 ≤ p1 ^ a1 := base_le_pow hp1.pos ha1
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
    calc M * p1 * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3
      _ < LIMIT := hnlt
  have hbody := checkP1Tree_sound hchk hidx_lt hp1_lim
  rw [hp1_eq] at hbody
  have hnot43 : notDiv43 p1 = true := notDiv43_of_prime_ge47 hp1 hp1_ge
  simp only [checkP1Body, hnot43, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hbody' : checkA1Loop M S p1 10 (p1 ^ 1) (sigmaPE p1 1) = true := by
    simpa [pow_one, sigmaPE_one] using hbody
  exact checkA1Loop_sound hMpos hModd h3M h5M hS_gt hp1 hp1_odd hp1_ge hbody' ha1 hp2 hp2_odd hp12
    ha2 hp3 hp23 ha3 hS1def hS2def hnlt hσ

private def checkE43Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * (47 * 49 * 51))
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * (47 * 49 * 51) then true
    else checkPrefixBody M (S0 * se) && checkE43Loop M0 S0 f (pe * 43) (se * 43 + 1)

private def checkE23Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * 43 * (47 * 49 * 51))
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * 43 * (47 * 49 * 51) then true
    else checkE43Loop M (S0 * se) 12 43 44 && checkE23Loop M0 S0 f (pe * 23) (se * 23 + 1)

private def checkE5Loop : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ 81 * pe * 23 * 43 * (47 * 49 * 51))
  | f + 1, pe, se =>
    let M := 81 * pe
    if LIMIT ≤ M * 23 * 43 * (47 * 49 * 51) then true
    else checkE23Loop M (121 * se) 14 23 24 && checkE5Loop f (pe * 5) (se * 5 + 1)

private lemma checkE43Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE43Loop M0 S0 f (43 ^ k) (sigmaPE 43 k) = true →
      ∀ {e43 : ℕ}, k ≤ e43 → M0 * 43 ^ e43 * (47 * 49 * 51) < LIMIT →
        checkPrefixBody (M0 * 43 ^ e43) (S0 * sigmaPE 43 e43) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e43 hke hsz
    simp only [checkE43Loop, decide_eq_true_eq] at hchk
    have hpow : 43 ^ k ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) hke
    have hle : M0 * 43 ^ k * (47 * 49 * 51) ≤ M0 * 43 ^ e43 * (47 * 49 * 51) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hpow)
    omega
  | succ f ih =>
    intro k hchk e43 hke hsz
    simp only [checkE43Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 43 ^ k * (47 * 49 * 51)
    · have hpow : 43 ^ k ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) hke
      have hle : M0 * 43 ^ k * (47 * 49 * 51) ≤ M0 * 43 ^ e43 * (47 * 49 * 51) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hpow)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e43 = k
    · subst heq; exact hchk.1
    · have hpe : 43 ^ k * 43 = 43 ^ (k + 1) := (pow_succ 43 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) hsz

private lemma checkE23Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE23Loop M0 S0 f (23 ^ k) (sigmaPE 23 k) = true →
      ∀ {e23 e43 : ℕ}, k ≤ e23 → 1 ≤ e43 → M0 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) < LIMIT →
        checkPrefixBody (M0 * 23 ^ e23 * 43 ^ e43) (S0 * sigmaPE 23 e23 * sigmaPE 43 e43) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e23 e43 hke he43 hsz
    simp only [checkE23Loop, decide_eq_true_eq] at hchk
    have h1 : 23 ^ k ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) hke
    have h2 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
    have hle : M0 * 23 ^ k * 43 * (47 * 49 * 51) ≤ M0 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2)
    omega
  | succ f ih =>
    intro k hchk e23 e43 hke he43 hsz
    simp only [checkE23Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 23 ^ k * 43 * (47 * 49 * 51)
    · have h1 : 23 ^ k ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) hke
      have h2 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hle : M0 * 23 ^ k * 43 * (47 * 49 * 51) ≤ M0 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e23 = k
    · subst heq
      have h43_1 : (43 : ℕ) = 43 ^ 1 := (pow_one 43).symm
      have h44_1 : (44 : ℕ) = sigmaPE 43 1 := by decide
      have h1 := hchk.1
      rw [h44_1, h43_1] at h1
      exact checkE43Loop_sound h1 he43 hsz
    · have hpe : 23 ^ k * 23 = 23 ^ (k + 1) := (pow_succ 23 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he43 hsz

private lemma checkE5Loop_sound :
    ∀ {f k : ℕ},
      checkE5Loop f (5 ^ k) (sigmaPE 5 k) = true →
      ∀ {e5 e23 e43 : ℕ}, k ≤ e5 → 1 ≤ e23 → 1 ≤ e43 →
        81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) < LIMIT →
        checkPrefixBody (81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43)
          (121 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e5 e23 e43 hke he23 he43 hsz
    simp only [checkE5Loop, decide_eq_true_eq] at hchk
    have h1 : 5 ^ k ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) hke
    have h2 : 23 ≤ 23 ^ e23 := base_le_pow (by norm_num) he23
    have h3 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
    have hle : 81 * 5 ^ k * 23 * 43 * (47 * 49 * 51) ≤
        81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h1) h2) h3)
    omega
  | succ f ih =>
    intro k hchk e5 e23 e43 hke he23 he43 hsz
    simp only [checkE5Loop] at hchk
    by_cases hlim : LIMIT ≤ 81 * 5 ^ k * 23 * 43 * (47 * 49 * 51)
    · have h1 : 5 ^ k ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) hke
      have h2 : 23 ≤ 23 ^ e23 := base_le_pow (by norm_num) he23
      have h3 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hle : 81 * 5 ^ k * 23 * 43 * (47 * 49 * 51) ≤
          81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h1) h2) h3)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e5 = k
    · subst heq
      have h23_1 : (23 : ℕ) = 23 ^ 1 := (pow_one 23).symm
      have h24_1 : (24 : ℕ) = sigmaPE 23 1 := by decide
      have h1 := hchk.1
      rw [h24_1, h23_1] at h1
      exact checkE23Loop_sound h1 he23 he43 hsz
    · have hpe : 5 ^ k * 5 = 5 ^ (k + 1) := (pow_succ 5 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he23 he43 hsz

/- Four tiny `decide +kernel` shards covering all `(e5 ≥ 2, e23 ≥ 1, e43 ≥ 1)` -/

private theorem shard_e5_2_e23_1 :
    checkE43Loop (81 * 25 * 23) (121 * 31 * 24) 12 43 44 = true := by
  decide +kernel

private theorem shard_e5_2_e23_2 :
    checkE43Loop (81 * 25 * 23 ^ 2) (121 * 31 * 553) 12 43 44 = true := by
  decide +kernel

private theorem shard_e5_2_e23_ge3 :
    checkE23Loop (81 * 25) (121 * 31) 12 (23 ^ 3) (sigmaPE 23 3) = true := by
  decide +kernel

private theorem shard_e5_ge3 :
    checkE5Loop 23 (5 ^ 3) (sigmaPE 5 3) = true := by
  decide +kernel

private lemma checkAllE5_sound {e5 e23 e43 : ℕ}
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43)
    (hsz : 81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43 * (47 * 49 * 51) < LIMIT) :
    checkPrefixBody (81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43)
      (121 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43) = true := by
  by_cases h5_2 : e5 = 2
  · subst h5_2
    have h5sq : (5 : ℕ) ^ 2 = 25 := by norm_num
    have hs5 : sigmaPE 5 2 = 31 := by decide
    rw [h5sq, hs5]
    rw [h5sq] at hsz
    by_cases h23_1 : e23 = 1
    · subst h23_1
      have h23p : (23 : ℕ) ^ 1 = 23 := by norm_num
      have hs23 : sigmaPE 23 1 = 24 := by decide
      rw [h23p, hs23]
      rw [h23p] at hsz
      have h43_1 : (43 : ℕ) = 43 ^ 1 := (pow_one 43).symm
      have h44_1 : (44 : ℕ) = sigmaPE 43 1 := by decide
      have h1 := shard_e5_2_e23_1
      rw [h44_1, h43_1] at h1
      exact checkE43Loop_sound h1 he43 hsz
    · by_cases h23_2 : e23 = 2
      · subst h23_2
        have hs23 : sigmaPE 23 2 = 553 := by decide
        rw [hs23]
        have h43_1 : (43 : ℕ) = 43 ^ 1 := (pow_one 43).symm
        have h44_1 : (44 : ℕ) = sigmaPE 43 1 := by decide
        have h1 := shard_e5_2_e23_2
        rw [h44_1, h43_1] at h1
        exact checkE43Loop_sound h1 he43 hsz
      · exact checkE23Loop_sound shard_e5_2_e23_ge3 (by omega : 3 ≤ e23) he43 hsz
  · exact checkE5Loop_sound shard_e5_ge3 (by omega : 3 ≤ e5) he23 he43 hsz

/- ### Part 5: Main theorem `h2_main` -/

private theorem h2_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2]
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ _ hn_lt hweird hdef
  -- Unpack xs = [(3, 4), (5, e5), (23, e23), (43, e43)]
  cases xs with
  | nil => cases hslots
  | cons x0 xs1 =>
    cases xs1 with
    | nil => cases hslots with | cons _ h => cases h
    | cons x1 xs2 =>
      cases xs2 with
      | nil => cases hslots with | cons _ h => cases h with | cons _ h => cases h
      | cons x2 xs3 =>
        cases xs3 with
        | nil =>
          cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
        | cons x3 xs4 =>
          cases xs4 with
          | cons _ _ =>
            cases hslots with
            | cons _ h => cases h with
              | cons _ h => cases h with
                | cons _ h => cases h with
                  | cons _ h => cases h
          | nil =>
            rcases x0 with ⟨p_3, e3⟩
            rcases x1 with ⟨p_5, e5⟩
            rcases x2 with ⟨p_23, e23⟩
            rcases x3 with ⟨p_43, e43⟩
            rcases List.forall₂_cons.mp hslots with ⟨⟨_, hp3eq, _, he3eq⟩, hslots⟩
            rcases List.forall₂_cons.mp hslots with ⟨⟨_, hp5eq, he5, _⟩, hslots⟩
            rcases List.forall₂_cons.mp hslots with ⟨⟨_, hp23eq, he23, _⟩, hslots⟩
            rcases List.forall₂_cons.mp hslots with ⟨⟨_, hp43eq, he43, _⟩, _⟩
            dsimp only at hp3eq he3eq hp5eq he5 hp23eq he23 hp43eq he43
            have he3 : e3 = 4 := (he3eq rfl).symm
            subst hp3eq; subst hp5eq; subst hp23eq; subst hp43eq; subst he3
            -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3)]
            cases ys with
            | nil => simp at hys_len
            | cons y1 ys1 =>
              cases ys1 with
              | nil => simp at hys_len
              | cons y2 ys2 =>
                cases ys2 with
                | nil => simp at hys_len
                | cons y3 ys3 =>
                  cases ys3 with
                  | cons _ _ => simp at hys_len
                  | nil =>
                    rcases y1 with ⟨p1, a1⟩
                    rcases y2 with ⟨p2, a2⟩
                    rcases y3 with ⟨p3, a3⟩
                    simp only [List.foldr] at hys_fold
                    rcases hys_fold with
                      ⟨hp1_ge45, _, hp1_prime, hp1_odd, ha1,
                       hp12, _, hp2_prime, hp2_odd, ha2,
                       hp23, _, hp3_prime, hp3_odd, ha3, _⟩
                    -- Boundary lower bounds: 47 ≤ p1, 49 ≤ p2, 51 ≤ p3
                    have hp1_ge47 : 47 ≤ p1 := by
                      have hne45 : p1 ≠ 45 := fun h => by
                        subst h; exact absurd hp1_prime (by decide)
                      have hne46 : p1 ≠ 46 := fun h => by
                        subst h; exact absurd hp1_prime (by decide)
                      omega
                    have hp2_ge49 : 49 ≤ p2 := by omega
                    have hp3_ge51 : 51 ≤ p3 := by omega
                    -- Rewrite n explicitly
                    set M := 81 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43
                    set n := M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
                    have hn_eq :
                        (([(3, 4), (5, e5), (23, e23), (43, e43)] ++
                            [(p1, a1), (p2, a2), (p3, a3)]).map
                          (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = n := by
                      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                        List.prod_cons, List.prod_nil, mul_one]
                      dsimp [n, M]; ring
                    rw [hn_eq] at hn_lt hweird hdef
                    change n < LIMIT at hn_lt
                    have hM_pos : 0 < M := by positivity
                    have hp1_pow_gt1 : 1 < p1 ^ a1 := by
                      calc 1 < p1 := hp1_prime.one_lt
                        _ ≤ p1 ^ a1 := base_le_pow hp1_prime.pos ha1
                    have hp2_pow_gt1 : 1 < p2 ^ a2 := by
                      calc 1 < p2 := hp2_prime.one_lt
                        _ ≤ p2 ^ a2 := base_le_pow hp2_prime.pos ha2
                    have hp3_pow_gt1 : 1 < p3 ^ a3 := by
                      calc 1 < p3 := hp3_prime.one_lt
                        _ ≤ p3 ^ a3 := base_le_pow hp3_prime.pos ha3
                    have hn_pos : 0 < n := by positivity
                    have hdef_of_prop : ∀ d, d ∣ n → d < n → ∑ x ∈ d.divisors, x < 2 * d := by
                      intro d hdvd hlt
                      have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
                      have hd_def := hdef d hmem
                      rw [Nat.Deficient] at hd_def
                      have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
                      omega
                    -- Coprimality and multiplicativity of σ
                    have hcop_pref : ∀ {q : ℕ}, q.Prime → 47 ≤ q → ∀ e, Nat.Coprime M (q ^ e) := by
                      intro q hq hq47 e
                      have h1 : Nat.Coprime 81 q :=
                        show Nat.Coprime (3 ^ 4) q from
                          ((coprime_of_prime_gt hq (by decide) (by omega)).symm).pow_left 4
                      have h2 : Nat.Coprime 5 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
                      have h3 : Nat.Coprime 23 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
                      have h4 : Nat.Coprime 43 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
                      exact (((h1.pow_right e).mul_left (h2.pow _ _)).mul_left (h3.pow _ _)).mul_left
                        (h4.pow _ _)
                    have hcop_M_p1 : Nat.Coprime M (p1 ^ a1) := hcop_pref hp1_prime hp1_ge47 a1
                    have hcop_M_p2 : Nat.Coprime M (p2 ^ a2) := hcop_pref hp2_prime (by omega) a2
                    have hcop_M_p3 : Nat.Coprime M (p3 ^ a3) := hcop_pref hp3_prime (by omega) a3
                    have hcop_p1_p2 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
                      ((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow _ _
                    have hcop_p1_p3 : Nat.Coprime (p1 ^ a1) (p3 ^ a3) :=
                      ((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow _ _
                    have hcop_p2_p3 : Nat.Coprime (p2 ^ a2) (p3 ^ a3) :=
                      ((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow _ _
                    have hcop_M1_p2 : Nat.Coprime (M * p1 ^ a1) (p2 ^ a2) :=
                      hcop_M_p2.mul_left hcop_p1_p2
                    have hcop_M2_p3 : Nat.Coprime (M * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
                      (hcop_M_p3.mul_left hcop_p1_p3).mul_left hcop_p2_p3
                    set S := 121 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43
                    have hS_eq : ∑ d ∈ M.divisors, d = S := by
                      have hc1 : Nat.Coprime (3 ^ 4) (5 ^ e5) :=
                        (by decide : Nat.Coprime 3 5).pow _ _
                      have hc2 : Nat.Coprime (3 ^ 4 * 5 ^ e5) (23 ^ e23) :=
                        ((by decide : Nat.Coprime 3 23).pow _ _).mul_left
                          ((by decide : Nat.Coprime 5 23).pow _ _)
                      have hc3 : Nat.Coprime (3 ^ 4 * 5 ^ e5 * 23 ^ e23) (43 ^ e43) :=
                        (((by decide : Nat.Coprime 3 43).pow _ _).mul_left
                          ((by decide : Nat.Coprime 5 43).pow _ _)).mul_left
                          ((by decide : Nat.Coprime 23 43).pow _ _)
                      have hM3 : M = 3 ^ 4 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43 := rfl
                      rw [hM3, sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2,
                        sum_divisors_mul_coprime hc1,
                        sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3),
                        sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5),
                        sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23),
                        sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 43)]
                      have h3 : sigmaPE 3 4 = 121 := by decide
                      rw [h3]
                    have hσ_n :
                        ∑ d ∈ n.divisors, d = S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
                      rw [show n = M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 from rfl,
                        sum_divisors_mul_coprime hcop_M2_p3, sum_divisors_mul_coprime hcop_M1_p2,
                        sum_divisors_mul_coprime hcop_M_p1, hS_eq,
                        sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
                        sum_divisors_prime_pow_eq_sigmaPE hp2_prime,
                        sum_divisors_prime_pow_eq_sigmaPE hp3_prime]
                    have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
                      have hab := hweird.1
                      rw [Nat.Abundant] at hab
                      have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
                      omega
                    -- Size bounds on M, p1, p2
                    have h5_ge25 : 25 ≤ 5 ^ e5 := by
                      calc 25 = 5 ^ 2 := by norm_num
                        _ ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
                    have h23_ge : 23 ≤ 23 ^ e23 := base_le_pow (by norm_num) he23
                    have h43_ge : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
                    have hM_ge_base : 2002725 ≤ M := by
                      have h1 : 81 * 25 * 23 * 43 ≤ M :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5_ge25) h23_ge) h43_ge
                      omega
                    have hp1_le_sz : p1 ≤ 79335 := by
                      have h1 : 2002725 * p1 * p1 * p1 < LIMIT := by
                        have h1a : p1 ≤ p1 ^ a1 := base_le_pow hp1_prime.pos ha1
                        have h2a : p1 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow hp2_prime.pos ha2)
                        have h3a : p1 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3_prime.pos ha3)
                        calc 2002725 * p1 * p1 * p1 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a
                          _ < LIMIT := hn_lt
                      by_contra hgt
                      have hge : 79336 ≤ p1 := by omega
                      have hcb : 2002725 * 79336 * 79336 * 79336 ≤ 2002725 * p1 * p1 * p1 :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge) hge
                      have hbad : LIMIT ≤ 2002725 * 79336 * 79336 * 79336 := by norm_num [LIMIT]
                      omega
                    have hp2_le_sz : p2 ≤ 3259420 := by
                      have h1 : 2002725 * 47 * p2 * p2 < LIMIT := by
                        have h1a : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
                        have h2a : p2 ≤ p2 ^ a2 := base_le_pow hp2_prime.pos ha2
                        have h3a : p2 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3_prime.pos ha3)
                        calc 2002725 * 47 * p2 * p2 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
                              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a
                          _ < LIMIT := hn_lt
                      by_contra hgt
                      have hge : 3259421 ≤ p2 := by omega
                      have hsq : 2002725 * 47 * 3259421 * 3259421 ≤ 2002725 * 47 * p2 * p2 :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge
                      have hbad : LIMIT ≤ 2002725 * 47 * 3259421 * 3259421 := by norm_num [LIMIT]
                      omega
                    -- Step 2: GoodCov lifting from 2025 = 81 * 25 up to M2 = M * p1^a1 * p2^a2
                    have hcov1 : GoodCov (2025 * 5 ^ (e5 - 2)).divisors (1703 * 5 ^ (e5 - 2)) :=
                      goodCov_mul_res_pow (by norm_num) (by decide) (by norm_num : (81 : ℕ) ∣ 2025)
                        (by decide : ¬ (5 : ℕ) ∣ 81) res5_cover base2025_goodCov (by norm_num)
                        (e5 - 2)
                    have hm1_eq : 2025 * 5 ^ (e5 - 2) = 81 * 5 ^ e5 := by
                      have h5 : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by
                        conv_rhs => rw [show e5 = (e5 - 2) + 2 by omega, pow_add]
                        ring
                      calc 2025 * 5 ^ (e5 - 2) = 81 * (25 * 5 ^ (e5 - 2)) := by ring
                        _ = 81 * 5 ^ e5 := by rw [h5]
                    rw [hm1_eq] at hcov1
                    set U1 := 1703 * 5 ^ (e5 - 2)
                    have hU1_ge : 1703 ≤ U1 :=
                      Nat.le_mul_of_pos_right 1703 (Nat.pow_pos (by norm_num))
                    have hU1_rat : 6812 * (121 * sigmaPE 5 e5) < 15125 * U1 := by
                      have h5eq := sigmaPE_mul_pred_eq (by norm_num : 1 ≤ 5) e5
                      have h5pow : 5 ^ (e5 + 1) = 125 * 5 ^ (e5 - 2) := by
                        conv_lhs => rw [show e5 + 1 = (e5 - 2) + 3 by omega, pow_add]
                        ring
                      have h4s : 4 * sigmaPE 5 e5 + 1 = 125 * 5 ^ (e5 - 2) := by
                        have : sigmaPE 5 e5 * (5 - 1) = 4 * sigmaPE 5 e5 := by ring
                        omega
                      dsimp [U1]
                      have hmul : 6812 * (121 * sigmaPE 5 e5) + 1703 * 121 =
                          15125 * (1703 * 5 ^ (e5 - 2)) := by
                        calc 6812 * (121 * sigmaPE 5 e5) + 1703 * 121
                            = 1703 * 121 * (4 * sigmaPE 5 e5 + 1) := by ring
                          _ = 1703 * 121 * (125 * 5 ^ (e5 - 2)) := by rw [h4s]
                          _ = 15125 * (1703 * 5 ^ (e5 - 2)) := by ring
                      omega
                    have hnd23 : ¬ (23 : ℕ) ∣ 81 * 5 ^ e5 :=
                      not_dvd_of_coprime_prime (by decide)
                        ((by decide : Nat.Coprime 81 23).mul_left
                          ((by decide : Nat.Coprime 5 23).pow_left e5))
                    have hcov2 := goodCov_mul_prime_pow_sig (by positivity) (by decide) hnd23 hcov1
                      (by omega) (by omega) e23
                    set U2 := U1 * sigmaPE 23 e23
                    have hsig23_ge : 24 ≤ sigmaPE 23 e23 := by
                      have := sigmaPE_ge_pow_add_one he23 (p := 23)
                      omega
                    have hU2_ge : 1703 * 24 ≤ U2 := Nat.mul_le_mul hU1_ge hsig23_ge
                    have hnd43 : ¬ (43 : ℕ) ∣ 81 * 5 ^ e5 * 23 ^ e23 :=
                      not_dvd_of_coprime_prime (by decide)
                        (((by decide : Nat.Coprime 81 43).mul_left
                          ((by decide : Nat.Coprime 5 43).pow_left e5)).mul_left
                          ((by decide : Nat.Coprime 23 43).pow_left e23))
                    have hcov3 := goodCov_mul_prime_pow_sig (by positivity) (by decide) hnd43 hcov2
                      (by omega) (by omega) e43
                    set U3 := U2 * sigmaPE 43 e43
                    have hsig43_ge : 44 ≤ sigmaPE 43 e43 := by
                      have := sigmaPE_ge_pow_add_one he43 (p := 43)
                      omega
                    have hU3_ge : 1703 * 24 * 44 ≤ U3 := Nat.mul_le_mul hU2_ge hsig43_ge
                    have hnd_p1 : ¬ p1 ∣ M :=
                      not_dvd_of_coprime_prime hp1_prime
                        (by simpa [pow_one] using hcop_pref hp1_prime hp1_ge47 1)
                    have hcov4 := goodCov_mul_prime_pow_sig hM_pos hp1_prime hnd_p1 hcov3
                      (by omega) (by omega) a1
                    set U4 := U3 * sigmaPE p1 a1
                    have hsigp1_ge : 48 ≤ sigmaPE p1 a1 := by
                      have h1 := sigmaPE_ge_pow_add_one ha1 (p := p1)
                      have h2 : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
                      omega
                    have hU4_ge : 1703 * 24 * 44 * 48 ≤ U4 := Nat.mul_le_mul hU3_ge hsigp1_ge
                    have hnd_p2 : ¬ p2 ∣ M * p1 ^ a1 := by
                      have hc1 : Nat.Coprime M p2 :=
                        by simpa [pow_one] using hcop_pref hp2_prime (by omega) 1
                      exact not_dvd_of_coprime_prime hp2_prime
                        (hc1.mul_left (((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow_left a1))
                    have hcov5 := goodCov_mul_prime_pow_sig (by positivity) hp2_prime hnd_p2 hcov4
                      (by omega) (by omega) a2
                    set U5 := U4 * sigmaPE p2 a2
                    have hsigp2_ge : 50 ≤ sigmaPE p2 a2 := by
                      have h1 := sigmaPE_ge_pow_add_one ha2 (p := p2)
                      have h2 : 49 ≤ p2 ^ a2 := le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2)
                      omega
                    have hU5_ge : 4316083200 ≤ U5 := by
                      have h1 : 1703 * 24 * 44 * 48 * 50 ≤ U5 := Nat.mul_le_mul hU4_ge hsigp2_ge
                      omega
                    set M2 := M * p1 ^ a1 * p2 ^ a2
                    set S2 := S * sigmaPE p1 a1 * sigmaPE p2 a2
                    have hU5_rat : 6812 * S2 < 15125 * U5 := by
                      set K := sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2
                      have hKpos : 0 < K := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                        (sigmaPE_pos 23 e23) (sigmaPE_pos 43 e43))
                        (sigmaPE_pos p1 a1)) (sigmaPE_pos p2 a2)
                      have hmul := Nat.mul_lt_mul_of_pos_right hU1_rat hKpos
                      calc 6812 * S2 = 6812 * (121 * sigmaPE 5 e5) * K := by dsimp [S2, S, K]; ring
                        _ < 15125 * U1 * K := hmul
                        _ = 15125 * U5 := by dsimp [U5, U4, U3, U2, K]; ring
                    -- Proper-divisor deficiencies
                    have hM_def : S < 2 * M := by
                      have hdvd : M ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _
                      have hlt_M : M < n := by
                        have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
                          calc 1 < p1 ^ a1 := hp1_pow_gt1
                            _ ≤ p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) := Nat.le_mul_of_pos_right _ (by positivity)
                            _ = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
                        calc M < M * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := lt_mul_of_one_lt_right hM_pos hgt
                          _ = n := by dsimp [n]; ring
                      exact hS_eq ▸ hdef_of_prop M hdvd hlt_M
                    have hS1_def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) := by
                      have hdvd : M * p1 ^ a1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
                      have hlt_M1 : M * p1 ^ a1 < n := by
                        have hgt : 1 < p2 ^ a2 * p3 ^ a3 :=
                          lt_of_lt_of_le hp2_pow_gt1 (Nat.le_mul_of_pos_right _ (by positivity))
                        calc M * p1 ^ a1 < (M * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3) :=
                              lt_mul_of_one_lt_right (by positivity) hgt
                          _ = n := by dsimp [n]; ring
                      have h := hdef_of_prop (M * p1 ^ a1) hdvd hlt_M1
                      rwa [sum_divisors_mul_coprime hcop_M_p1, hS_eq,
                        sum_divisors_prime_pow_eq_sigmaPE hp1_prime] at h
                    have hS2_def : S2 < 2 * M2 := by
                      have hdvd : M2 ∣ n := dvd_mul_right _ _
                      have hlt_M2 : M2 < n := lt_mul_of_one_lt_right (by positivity) hp3_pow_gt1
                      have h := hdef_of_prop M2 hdvd hlt_M2
                      rwa [sum_divisors_mul_coprime hcop_M1_p2, sum_divisors_mul_coprime hcop_M_p1,
                        hS_eq, sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
                        sum_divisors_prime_pow_eq_sigmaPE hp2_prime] at h
                    -- Prove isGap Δ = true (handling both 2*p3 + 22 ≤ U5 and U5 < 2*p3 + 22)
                    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
                    have hΔ_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ := (Nat.add_sub_of_le hab_n.le).symm
                    have hΔ_mul : 50 * Δ < 2 * n := by
                      have hr3 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 51) hp3_ge51 a3
                      have h1 : (∑ d ∈ n.divisors, d) * 50 < 2 * n * 51 := by
                        have hmul := nat_mul_lt_mul hS2_def hr3
                        calc (∑ d ∈ n.divisors, d) * 50
                            = S2 * (sigmaPE p3 a3 * (51 - 1)) := by rw [hσ_n]; dsimp [S2]; ring
                          _ < 2 * M2 * (51 * p3 ^ a3) := hmul
                          _ = 2 * n * 51 := by dsimp [n, M2]; ring
                      exact delta_mul50_of_sigma_lt hΔ_eq h1
                    have hΔ_lt_n : Δ < n := by omega
                    have hnd_p3 : ¬ p3 ∣ M2 := by
                      have hc1 : Nat.Coprime M p3 :=
                        by simpa [pow_one] using hcop_pref hp3_prime (by omega) 1
                      exact not_dvd_of_coprime_prime hp3_prime
                        ((hc1.mul_left (((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow_left a1)).mul_left
                          (((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow_left a2))
                    have hM2_div_sub : M2.divisors ⊆ n.divisors := by
                      intro x hx
                      exact Nat.mem_divisors.mpr
                        ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, hn_pos.ne'⟩
                    have hΔ_gap : isGap Δ = true := by
                      by_cases hp3_sm : 2 * p3 + 22 ≤ U5
                      · have hcov6 := goodCov_mul_prime_pow_sig (by positivity) hp3_prime hnd_p3
                          hcov5 (by omega) hp3_sm a3
                        set U6 := U5 * sigmaPE p3 a3
                        have hU6_rat : 6812 * (∑ d ∈ n.divisors, d) < 15125 * U6 := by
                          have hmul := Nat.mul_lt_mul_of_pos_right hU5_rat (sigmaPE_pos p3 a3)
                          calc 6812 * (∑ d ∈ n.divisors, d)
                              = 6812 * S2 * sigmaPE p3 a3 := by rw [hσ_n]; dsimp [S2]; ring
                            _ < 15125 * U5 * sigmaPE p3 a3 := hmul
                            _ = 15125 * U6 := by dsimp [U6]; ring
                        have ⟨hΔ_le_U6, _⟩ := delta_le_of_mul_50_U6 hU6_rat hab_n hΔ_mul
                        by_contra hng
                        have hf : isGap Δ = false := Bool.eq_false_iff.mpr hng
                        rcases hcov6 Δ hΔ_le_U6 hf with ⟨T, hTsub, hTsum⟩
                        have hTprop : T ⊆ n.properDivisors :=
                          subset_properDivisors_of_sum_lt hTsub (hTsum.trans_lt hΔ_lt_n)
                        exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab_n hTprop hTsum)
                      · -- Case B: U5 < 2 * p3 + 22
                        have ha3_eq1 : a3 = 1 := by
                          by_contra hne1
                          have ha3_2 : 2 ≤ a3 := by omega
                          have hM2_ge : 4612275675 ≤ M2 := by
                            have h1a : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
                            have h2a : 49 ≤ p2 ^ a2 := le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2)
                            have h1 : 2002725 * 47 * 49 ≤ M2 :=
                              Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a
                            omega
                          have hp3_sq : 4612275675 * p3 * p3 < LIMIT := by
                            have hpow : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3_prime.pos ha3_2
                            calc 4612275675 * p3 * p3 = 4612275675 * p3 ^ 2 := by ring
                              _ ≤ M2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hpow
                              _ < LIMIT := hn_lt
                          have hp3_le : p3 ≤ 465631 := by
                            by_contra hgt
                            have hge : 465632 ≤ p3 := by omega
                            have h2 : 4612275675 * 465632 * 465632 ≤ 4612275675 * p3 * p3 :=
                              Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge
                            have hbad : LIMIT ≤ 4612275675 * 465632 * 465632 := by norm_num [LIMIT]
                            omega
                          omega
                        by_cases hΔ_le5 : Δ ≤ U5
                        · by_contra hng
                          have hf : isGap Δ = false := Bool.eq_false_iff.mpr hng
                          rcases hcov5 Δ hΔ_le5 hf with ⟨T, hTsub, hTsum⟩
                          have hTprop : T ⊆ n.properDivisors :=
                            subset_properDivisors_of_sum_lt (Finset.Subset.trans hTsub hM2_div_sub)
                              (hTsum.trans_lt hΔ_lt_n)
                          exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab_n hTprop hTsum)
                        · -- U5 < Δ and a3 = 1
                          set D2 := 2 * M2 - S2
                          have hD2_rel : Δ + D2 * p3 = S2 := by
                            have hσ1 : ∑ d ∈ n.divisors, d = S2 * (p3 + 1) := by
                              rw [hσ_n, ha3_eq1, sigmaPE_one]
                            have hn1 : n = M2 * p3 := by dsimp [n, M2]; rw [ha3_eq1, pow_one]
                            have hD2_eq : D2 + S2 = 2 * M2 := by omega
                            have h1 : 2 * n = D2 * p3 + S2 * p3 := by
                              rw [hn1, ← mul_assoc, ← hD2_eq, add_mul]
                            have h2 : S2 * (p3 + 1) = S2 * p3 + S2 := by ring
                            omega
                          by_cases hD2_ge3 : 3 ≤ D2
                          · have hS2_ge : Δ + 3 * p3 ≤ S2 := by
                              have := Nat.mul_le_mul_right p3 hD2_ge3
                              omega
                            exact False.elim (subcase_B2_contra hU5_rat hU5_ge (by omega)
                              (by omega) hS2_ge)
                          · by_cases hD2_eq2 : D2 = 2
                            · have hS2_eq : Δ + 2 * p3 = S2 := by rw [hD2_eq2] at hD2_rel; exact hD2_rel
                              have ⟨hlo, hhi, hp3_le_Δ⟩ :=
                                subcase_B3_bounds hU5_rat hU5_ge (by omega) (by omega) hS2_eq
                              rcases hcov5 (Δ - p3) hhi (isGap_false_of_ge23 hlo) with ⟨T, hTsub, hTsum⟩
                              have hp3_notT : p3 ∉ T := fun hm =>
                                hnd_p3 (Nat.dvd_of_mem_divisors (hTsub hm))
                              have hp3_mem_n : p3 ∈ n.divisors := by
                                refine Nat.mem_divisors.mpr ⟨?_, hn_pos.ne'⟩
                                dsimp [n]; rw [ha3_eq1, pow_one]; exact dvd_mul_left p3 M2
                              have hTins_sub : insert p3 T ⊆ n.divisors :=
                                Finset.insert_subset hp3_mem_n (Finset.Subset.trans hTsub hM2_div_sub)
                              have hTins_sum : ∑ x ∈ insert p3 T, x = Δ := by
                                rw [Finset.sum_insert hp3_notT, hTsum]; omega
                              have hTprop : insert p3 T ⊆ n.properDivisors :=
                                subset_properDivisors_of_sum_lt hTins_sub (hTins_sum.trans_lt hΔ_lt_n)
                              exact False.elim (hweird.2 (pseudoperfect_of_sub_eq hn_pos hab_n hTprop hTins_sum))
                            · -- D2 = 1 => S2 = 2*M2 - 1 is odd => e23, e43, a1, a2 ≥ 2 => M2 > 10^16 => p3 < 10^5
                              have hD2_1 : D2 = 1 := by omega
                              have hS2_odd : Odd S2 := ⟨M2 - 1, by omega⟩
                              dsimp only [S2, S] at hS2_odd
                              rcases Nat.odd_mul.mp hS2_odd with ⟨hS2a, hoddp2⟩
                              rcases Nat.odd_mul.mp hS2a with ⟨hS2b, hoddp1⟩
                              rcases Nat.odd_mul.mp hS2b with ⟨hS2c, hodd43⟩
                              rcases Nat.odd_mul.mp hS2c with ⟨_, hodd23⟩
                              have he23_2 : 2 ≤ e23 := ge_two_of_odd_sigmaPE (by decide) he23 hodd23
                              have he43_2 : 2 ≤ e43 := ge_two_of_odd_sigmaPE (by decide) he43 hodd43
                              have ha1_2 : 2 ≤ a1 := ge_two_of_odd_sigmaPE hp1_odd ha1 hoddp1
                              have ha2_2 : 2 ≤ a2 := ge_two_of_odd_sigmaPE hp2_odd ha2 hoddp2
                              have hM2_big : 10505228099850225 ≤ M2 := by
                                have h23s : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) he23_2
                                have h43s : 43 ^ 2 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43_2
                                have hp1s : 47 ^ 2 ≤ p1 ^ a1 :=
                                  le_trans (Nat.pow_le_pow_left hp1_ge47 2) (Nat.pow_le_pow_right hp1_prime.pos ha1_2)
                                have hp2s : 49 ^ 2 ≤ p2 ^ a2 :=
                                  le_trans (Nat.pow_le_pow_left hp2_ge49 2) (Nat.pow_le_pow_right hp2_prime.pos ha2_2)
                                have h1 : 81 * 25 * 23 ^ 2 * 43 ^ 2 * 47 ^ 2 * 49 ^ 2 ≤ M2 :=
                                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                                    (Nat.mul_le_mul_left 81 h5_ge25) h23s) h43s) hp1s) hp2s
                                norm_num at h1; omega
                              have hp3_small : 10505228099850225 * p3 < LIMIT := by
                                calc 10505228099850225 * p3 ≤ M2 * p3 := Nat.mul_le_mul_right p3 hM2_big
                                  _ = n := by dsimp [n, M2]; rw [ha3_eq1, pow_one]
                                  _ < LIMIT := hn_lt
                              norm_num [LIMIT] at hp3_small
                              omega
                    -- Eliminate 11 and 22 using 11 | σ(3^4) = 121 | σ(n) and 11 ∤ n
                    have h11_dvd_σ : 11 ∣ ∑ d ∈ n.divisors, d := by
                      rw [hσ_n]
                      refine ⟨11 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43 *
                        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp [S2, S]; ring⟩
                    have h11_nd_n : ¬ 11 ∣ n := by
                      have hc : Nat.Coprime n 11 := by
                        have h1 : Nat.Coprime 81 11 := by decide
                        have h2 : Nat.Coprime 5 11 := by decide
                        have h3 : Nat.Coprime 23 11 := by decide
                        have h4 : Nat.Coprime 43 11 := by decide
                        have hp1c : Nat.Coprime p1 11 := coprime_of_prime_gt hp1_prime (by decide) (by omega)
                        have hp2c : Nat.Coprime p2 11 := coprime_of_prime_gt hp2_prime (by decide) (by omega)
                        have hp3c : Nat.Coprime p3 11 := coprime_of_prime_gt hp3_prime (by decide) (by omega)
                        dsimp [n, M]
                        exact (((((h1.mul_left (h2.pow_left e5)).mul_left (h3.pow_left e23)).mul_left
                          (h4.pow_left e43)).mul_left (hp1c.pow_left a1)).mul_left
                          (hp2c.pow_left a2)).mul_left (hp3c.pow_left a3)
                      exact not_dvd_of_coprime_prime (by decide) hc
                    have h11_nd_Δ : ¬ 11 ∣ Δ := fun h11Δ => by
                      have h11_2n : 11 ∣ 2 * n := (Nat.dvd_add_left h11Δ).mp (hΔ_eq ▸ h11_dvd_σ)
                      exact h11_nd_n ((Nat.Prime.dvd_mul (by decide : Nat.Prime 11)).mp h11_2n |>.resolve_left
                        (by decide))
                    have hΔ_27 : Δ = 2 ∨ Δ = 7 := eq_two_or_seven_of_isGap_not_dvd11 hΔ_gap h11_nd_Δ
                    -- Eliminate Δ = 7 by odd σ(n) + 3 ∤ σ(43^2) + size > 10^21
                    have hΔ_eq2 : Δ = 2 := by
                      rcases hΔ_27 with h2 | h7
                      · exact h2
                      · exfalso
                        have hσ_odd : Odd (∑ d ∈ n.divisors, d) := ⟨n + 3, by omega⟩
                        rw [hσ_n] at hσ_odd
                        dsimp only [S2, S] at hσ_odd
                        rcases Nat.odd_mul.mp hσ_odd with ⟨hσa, hoddp3⟩
                        rcases Nat.odd_mul.mp hσa with ⟨hσb, hoddp2⟩
                        rcases Nat.odd_mul.mp hσb with ⟨hσc, hoddp1⟩
                        rcases Nat.odd_mul.mp hσc with ⟨hσd, hodd43⟩
                        rcases Nat.odd_mul.mp hσd with ⟨_, hodd23⟩
                        have he23_2 : 2 ≤ e23 := ge_two_of_odd_sigmaPE (by decide) he23 hodd23
                        have he43_2 : 2 ≤ e43 := ge_two_of_odd_sigmaPE (by decide) he43 hodd43
                        have ha1_2 : 2 ≤ a1 := ge_two_of_odd_sigmaPE hp1_odd ha1 hoddp1
                        have ha2_2 : 2 ≤ a2 := ge_two_of_odd_sigmaPE hp2_odd ha2 hoddp2
                        have ha3_2 : 2 ≤ a3 := ge_two_of_odd_sigmaPE hp3_odd ha3 hoddp3
                        have he43_ne2 : e43 ≠ 2 := fun h2 => by
                          subst h2
                          have h3σ : 3 ∣ ∑ d ∈ n.divisors, d := by
                            rw [hσ_n]
                            have h43s : sigmaPE 43 2 = 3 * 631 := by decide
                            refine ⟨121 * sigmaPE 5 e5 * sigmaPE 23 e23 * 631 *
                              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by
                              dsimp [S2, S]; rw [h43s]; ring⟩
                          have h3n : 3 ∣ n := by
                            refine ⟨27 * 5 ^ e5 * 23 ^ e23 * 43 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3,
                              by dsimp [n, M]; ring⟩
                          have h3Δ : 3 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp
                            (hΔ_eq ▸ h3σ)
                          rw [h7] at h3Δ
                          exact absurd h3Δ (by decide)
                        have he43_ne3 : e43 ≠ 3 := fun h3 => by
                          subst h3
                          have h43e : sigmaPE 43 3 = 81400 := by decide
                          rw [h43e] at hodd43
                          rcases hodd43 with ⟨k, hk⟩
                          omega
                        have he43_4 : 4 ≤ e43 := by omega
                        have hn_big : 50522257733976594731025 ≤ n := by
                          have h23s : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) he23_2
                          have h43q : 43 ^ 4 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43_4
                          have hp1s : 47 ^ 2 ≤ p1 ^ a1 :=
                            le_trans (Nat.pow_le_pow_left hp1_ge47 2) (Nat.pow_le_pow_right hp1_prime.pos ha1_2)
                          have hp2s : 49 ^ 2 ≤ p2 ^ a2 :=
                            le_trans (Nat.pow_le_pow_left hp2_ge49 2) (Nat.pow_le_pow_right hp2_prime.pos ha2_2)
                          have hp3s : 51 ^ 2 ≤ p3 ^ a3 :=
                            le_trans (Nat.pow_le_pow_left hp3_ge51 2) (Nat.pow_le_pow_right hp3_prime.pos ha3_2)
                          have h1 : 81 * 25 * 23 ^ 2 * 43 ^ 4 * 47 ^ 2 * 49 ^ 2 * 51 ^ 2 ≤ n :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                              (Nat.mul_le_mul_left 81 h5_ge25) h23s) h43q) hp1s) hp2s) hp3s
                          norm_num at h1; omega
                        norm_num [LIMIT] at hn_lt; omega
                    -- Step 3: Discharge Δ = 2 via the 4 compact decide +kernel shards
                    have hModd : Odd M := by
                      dsimp [M]
                      exact (((by decide : Odd 81).mul ((by decide : Odd 5).pow)).mul
                        ((by decide : Odd 23).pow)).mul ((by decide : Odd 43).pow)
                    have h3M : 3 ∣ M := ⟨27 * 5 ^ e5 * 23 ^ e23 * 43 ^ e43, by dsimp [M]; ring⟩
                    have h5M : 5 ∣ M := by
                      have h5d : 5 ∣ 5 ^ e5 := dvd_pow_self 5 (by omega)
                      rcases h5d with ⟨k, hk⟩
                      exact ⟨81 * k * 23 ^ e23 * 43 ^ e43, by dsimp [M]; rw [hk]; ring⟩
                    have hS_gt2 : 2 < S := by
                      have h1 := sigmaPE_pos 5 e5
                      have h2 := sigmaPE_pos 23 e23
                      have h3 := sigmaPE_pos 43 e43
                      have hprod : 1 ≤ sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43 :=
                        Nat.mul_pos (Nat.mul_pos h1 h2) h3
                      dsimp [S]
                      calc 2 < 121 := by norm_num
                        _ ≤ 121 * (sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43) :=
                            Nat.le_mul_of_pos_right 121 hprod
                        _ = 121 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 43 e43 := by ring
                    have hsz_pref : M * (47 * 49 * 51) < LIMIT := by
                      have h1 : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
                      have h2 : 49 ≤ p2 ^ a2 := le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2)
                      have h3 : 51 ≤ p3 ^ a3 := le_trans hp3_ge51 (base_le_pow hp3_prime.pos ha3)
                      calc M * (47 * 49 * 51) = M * 47 * 49 * 51 := by ring
                        _ ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
                            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3
                        _ < LIMIT := hn_lt
                    have hchk := checkAllE5_sound he5 he23 he43 hsz_pref
                    have hσ_eq : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
                        2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 2 := by
                      rw [← hσ_n, hΔ_eq, hΔ_eq2]
                    exact checkPrefixBody_sound hM_pos hModd h3M h5M hS_gt2 hM_def hp1_prime hp1_odd
                      hp1_ge47 ha1 hp2_prime hp2_odd hp12 ha2 hp3_prime hp23 ha3 hS1_def hS2_def
                      hn_lt hσ_eq hchk

end Erdos470Cutoff45H2_3_5_23_43

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2 :=
  Erdos470Cutoff45H2_3_5_23_43.h2_main
