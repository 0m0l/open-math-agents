import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Cutoff-91 Closure for `[(3,4,false),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(59,1,false)]` + 4 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3`:
`closes [(3, 4, false), (7, 1, true), (19, 1, false), (29, 1, false), (31, 1, false), (59, 1, false)] 91 4 (10 ^ 21)`.

## Proof structure
1. **Boundary and size bounds:**
   - Composites `91, 93, 95, 99, 105` and odd primality give `97 ≤ p1`, `101 ≤ p2`, `103 ≤ p3`, `107 ≤ p4`.
   - From `571410693 ≤ M` and `n < 10^21`: `p1 ≤ 1150`, `p2 ≤ 2622`, `p3 ≤ 13365`, `p4 ≤ 1734288`.
2. **Unconditional `GoodCov` lifting from `10773 = 3^4 * 7 * 19` to `Δ ∈ {2, 6, 14, 18, 42}`:**
   - `base10773_goodCov` covers `[0, 8541]` in `(10773).divisors` outside `{2, 5, 6, 14, 15, 18, 42, 45}`
     (from 9-element seed `[1, 3, 7, 9, 19, 21, 27, 57, 63]` covering `[0, 161]` + 10-step insert chain).
   - Lifting via `goodCov_mul_res_pow` across `3^(e3 - 4)` (residue witnesses `≤ 8` in `(133).divisors`)
     and `19^(e19 - 1)` (residue witnesses `≤ 37` in `(567).divisors`), then via `goodCov_mul_prime_pow`
     (`47 * p + 44 ≤ U`, >5.6M× margin on `p4`) across `29^e29`, `31^e31`, `59^e59`, `p1^a1`, `p2^a2`,
     `p3^a3`, `p4^a4` yields `GoodCov n.divisors U9` with `10773 * U9 = 8541 * n`.
   - Deficiency of `n / p4^a4` and `107 ≤ p4` give `106 * Δ < 2 * n`, hence `Δ ≤ U9` and `Δ < n`,
     forcing `isGap Δ = true`. Since `4 ∣ 8 = σ(7) ∣ σ(n)` and `Odd n`, `Δ % 4 = 2`, leaving
     `Δ ∈ {2, 6, 14, 18, 42}`.
3. **Unitary-divisor GCD pruning + zero-`Nat.sqrt` 8-shard certificate:**
   - For every unitary divisor `M_k ∣ n` with `S_k = σ(M_k) ∣ σ(n)`, `Nat.gcd M_k S_k ∣ Δ`, filtering
     a 5-bit delta mask for `{2, 6, 14, 18, 42}` at prefix, `(p1, a1)`, `(p2, a2)`, and `(p3, a3)` levels.
   - Combined with `p1_cap_of_abundant4`, `p2_cap_of_abundant3`, `bound_4_M2_S2_sq`, `notDiv89`,
     `mod_eq_zero_a3_1_a4_1`, and `unique_p4_ge2`, only `12,166` `notDiv89`-filtered `p3` checks
     (`5,112` surviving GCD, `0` `a4 = 1` modular hits, `10` active `a4 ≥ 2` checks) remain across the
     entire box. Eight balanced `decide +kernel` shards certify no solution exists.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `9732ccfce618d723a3615b9980662b3129407a86`.
- Adapts pure-`ℕ` `sigmaPE`, `GoodCov` lifting, 5-bit `filterMask`, `bound_4_M_S_sq`,
  `mod_eq_zero_a_1_a_1`, `unique_p_ge2`, and zero-`Nat.sqrt` tree certificates from `@bdolan02`'s
  accepted cutoff-45 `(3^4, 5^2+, 23+, 43+)` H2 and cutoff-45 `(3^3, 7+, 23+, 31+, 37+, 43+)` H2 proofs.
- Proof formalization of `H3`: `@bdolan02`.
-/

namespace Erdos470Cutoff91H3_3_7_19_29_31_59

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, pseudoperfect, and abundance-cap helpers -/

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

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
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

private lemma p1_cap_of_abundant4 {M S p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hSpos : 0 < S) (hSdef : S < 2 * M) (hp1 : 1 < p1)
    (hp12 : p1 ≤ p2) (hp13 : p1 ≤ p3) (hp14 : p1 ≤ p4)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    (2 * M - S) * p1 < 8 * M := by
  have hr1 := sigmaPE_ratio_lt_of_ge hp1 le_rfl a1
  have hr2 := sigmaPE_ratio_lt_of_ge hp1 hp12 a2
  have hr3 := sigmaPE_ratio_lt_of_ge hp1 hp13 a3
  have hr4 := sigmaPE_ratio_lt_of_ge hp1 hp14 a4
  have hmul : sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 - 1)) *
      (sigmaPE p3 a3 * (p1 - 1)) * (sigmaPE p4 a4 * (p1 - 1)) <
      (p1 * p1 ^ a1) * (p1 * p2 ^ a2) * (p1 * p3 ^ a3) * (p1 * p4 ^ a4) :=
    nat_mul_lt_mul (nat_mul_lt_mul (nat_mul_lt_mul hr1 hr2) hr3) hr4
  have hmulS := Nat.mul_lt_mul_of_pos_left hmul hSpos
  have hpow_pos : 0 < (p1 - 1) ^ 4 := Nat.pow_pos (by omega)
  have hab' := Nat.mul_lt_mul_of_pos_right hab hpow_pos
  have hcomb : 2 * M * (p1 - 1) ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      S * p1 ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    calc 2 * M * (p1 - 1) ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (p1 - 1) ^ 4 := by ring
      _ < S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p1 - 1) ^ 4 := hab'
      _ = S * (sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 - 1)) *
            (sigmaPE p3 a3 * (p1 - 1)) * (sigmaPE p4 a4 * (p1 - 1))) := by ring
      _ < S * ((p1 * p1 ^ a1) * (p1 * p2 ^ a2) * (p1 * p3 ^ a3) * (p1 * p4 ^ a4)) := hmulS
      _ = S * p1 ^ 4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  have hq4 : 2 * M * (p1 - 1) ^ 4 < S * p1 ^ 4 := Nat.lt_of_mul_lt_mul_right hcomb
  have hsub4 : p1 ^ 4 ≤ (p1 - 1) ^ 4 + 4 * p1 ^ 3 := by
    obtain ⟨q, rfl⟩ : ∃ q, p1 = q + 1 := ⟨p1 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hq_sq : 0 ≤ q * q := Nat.zero_le _
    nlinarith
  have h1 : 2 * M * p1 ^ 4 < S * p1 ^ 4 + 8 * M * p1 ^ 3 := by
    have h2 : 2 * M * p1 ^ 4 ≤ 2 * M * (p1 - 1) ^ 4 + 8 * M * p1 ^ 3 := by
      calc 2 * M * p1 ^ 4 ≤ 2 * M * ((p1 - 1) ^ 4 + 4 * p1 ^ 3) := Nat.mul_le_mul_left _ hsub4
        _ = 2 * M * (p1 - 1) ^ 4 + 8 * M * p1 ^ 3 := by ring
    omega
  set D := 2 * M - S
  have hD_eq : D + S = 2 * M := by omega
  have h2 : D * p1 * p1 ^ 3 < 8 * M * p1 ^ 3 := by
    have hexp : 2 * M * p1 ^ 4 = D * p1 * p1 ^ 3 + S * p1 ^ 4 := by
      rw [← hD_eq]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma p2_cap_of_abundant3 {M1 S1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hS1pos : 0 < S1) (hS1def : S1 < 2 * M1) (hp2 : 1 < p2) (hp23 : p2 ≤ p3) (hp24 : p2 ≤ p4)
    (hab : 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    (2 * M1 - S1) * p2 < 6 * M1 := by
  have hr2 := sigmaPE_ratio_lt_of_ge hp2 le_rfl a2
  have hr3 := sigmaPE_ratio_lt_of_ge hp2 hp23 a3
  have hr4 := sigmaPE_ratio_lt_of_ge hp2 hp24 a4
  have hmul : sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 - 1)) * (sigmaPE p4 a4 * (p2 - 1)) <
      (p2 * p2 ^ a2) * (p2 * p3 ^ a3) * (p2 * p4 ^ a4) :=
    nat_mul_lt_mul (nat_mul_lt_mul hr2 hr3) hr4
  have hmulS := Nat.mul_lt_mul_of_pos_left hmul hS1pos
  have hpow_pos : 0 < (p2 - 1) ^ 3 := Nat.pow_pos (by omega)
  have hab' := Nat.mul_lt_mul_of_pos_right hab hpow_pos
  have hcomb : 2 * M1 * (p2 - 1) ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      S1 * p2 ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    calc 2 * M1 * (p2 - 1) ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (p2 - 1) ^ 3 := by ring
      _ < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p2 - 1) ^ 3 := hab'
      _ = S1 * (sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 - 1)) * (sigmaPE p4 a4 * (p2 - 1))) := by
          ring
      _ < S1 * ((p2 * p2 ^ a2) * (p2 * p3 ^ a3) * (p2 * p4 ^ a4)) := hmulS
      _ = S1 * p2 ^ 3 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  have hcube : 2 * M1 * (p2 - 1) ^ 3 < S1 * p2 ^ 3 := Nat.lt_of_mul_lt_mul_right hcomb
  have hsub_cube : p2 ^ 3 ≤ (p2 - 1) ^ 3 + 3 * p2 ^ 2 := by
    obtain ⟨q, rfl⟩ : ∃ q, p2 = q + 1 := ⟨p2 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h1 : 2 * M1 * p2 ^ 3 < S1 * p2 ^ 3 + 6 * M1 * p2 ^ 2 := by
    have h2 : 2 * M1 * p2 ^ 3 ≤ 2 * M1 * (p2 - 1) ^ 3 + 6 * M1 * p2 ^ 2 := by
      calc 2 * M1 * p2 ^ 3 ≤ 2 * M1 * ((p2 - 1) ^ 3 + 3 * p2 ^ 2) := Nat.mul_le_mul_left _ hsub_cube
        _ = 2 * M1 * (p2 - 1) ^ 3 + 6 * M1 * p2 ^ 2 := by ring
    omega
  set D1 := 2 * M1 - S1
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have h2 : D1 * p2 * p2 ^ 2 < 6 * M1 * p2 ^ 2 := by
    have hexp : 2 * M1 * p2 ^ 3 = D1 * p2 * p2 ^ 2 + S1 * p2 ^ 3 := by
      rw [← hD1_eq]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma p3_cap_of_abundant2 {M2 S2 p3 a3 p4 a4 : ℕ}
    (hS2pos : 0 < S2) (hS2def : S2 < 2 * M2) (hp3 : 1 < p3) (hp34 : p3 ≤ p4)
    (hab : 2 * (M2 * p3 ^ a3 * p4 ^ a4) < S2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    (2 * M2 - S2) * p3 < 4 * M2 := by
  have hr3 := sigmaPE_ratio_lt_of_ge hp3 le_rfl a3
  have hr4 := sigmaPE_ratio_lt_of_ge hp3 hp34 a4
  have hmul : sigmaPE p3 a3 * (p3 - 1) * (sigmaPE p4 a4 * (p3 - 1)) <
      (p3 * p3 ^ a3) * (p3 * p4 ^ a4) := nat_mul_lt_mul hr3 hr4
  have hmulS := Nat.mul_lt_mul_of_pos_left hmul hS2pos
  have hpow_pos : 0 < (p3 - 1) ^ 2 := Nat.pow_pos (by omega)
  have hab' := Nat.mul_lt_mul_of_pos_right hab hpow_pos
  have hcomb : 2 * M2 * (p3 - 1) ^ 2 * (p3 ^ a3 * p4 ^ a4) <
      S2 * p3 ^ 2 * (p3 ^ a3 * p4 ^ a4) := by
    calc 2 * M2 * (p3 - 1) ^ 2 * (p3 ^ a3 * p4 ^ a4)
        = 2 * (M2 * p3 ^ a3 * p4 ^ a4) * (p3 - 1) ^ 2 := by ring
      _ < S2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p3 - 1) ^ 2 := hab'
      _ = S2 * (sigmaPE p3 a3 * (p3 - 1) * (sigmaPE p4 a4 * (p3 - 1))) := by ring
      _ < S2 * ((p3 * p3 ^ a3) * (p3 * p4 ^ a4)) := hmulS
      _ = S2 * p3 ^ 2 * (p3 ^ a3 * p4 ^ a4) := by ring
  have hsq : 2 * M2 * (p3 - 1) ^ 2 < S2 * p3 ^ 2 := Nat.lt_of_mul_lt_mul_right hcomb
  have hsub_sq : p3 ^ 2 ≤ (p3 - 1) ^ 2 + 2 * p3 := by
    obtain ⟨q, rfl⟩ : ∃ q, p3 = q + 1 := ⟨p3 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h1 : 2 * M2 * p3 ^ 2 < S2 * p3 ^ 2 + 4 * M2 * p3 := by
    have h2 : 2 * M2 * p3 ^ 2 ≤ 2 * M2 * (p3 - 1) ^ 2 + 4 * M2 * p3 := by
      calc 2 * M2 * p3 ^ 2 ≤ 2 * M2 * ((p3 - 1) ^ 2 + 2 * p3) := Nat.mul_le_mul_left _ hsub_sq
        _ = 2 * M2 * (p3 - 1) ^ 2 + 4 * M2 * p3 := by ring
    omega
  set D2 := 2 * M2 - S2
  have hD2_eq : D2 + S2 = 2 * M2 := by omega
  have h2 : D2 * p3 * p3 < 4 * M2 * p3 := by
    have hexp : 2 * M2 * p3 ^ 2 = D2 * p3 * p3 + S2 * p3 ^ 2 := by
      rw [← hD2_eq]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

/- ### Part 2: `GoodCov` for `10773 = 3^4 * 7 * 19` and prime-power lifting -/

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 14 || s == 15 || s == 18 || s == 42 || s == 45

private lemma isGap_false_of_ge46 {s : ℕ} (hs : 46 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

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

private def seed9List : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57, 63]

private def extra10List : List ℕ := [81, 133, 171, 189, 399, 513, 567, 1197, 1539, 3591]

private lemma seed9_goodCov : GoodCov seed9List.toFinset 161 := by
  have hchk : (List.range 162).all
      (fun s => isGap s || canMake seed9List s) = true := by
    decide +kernel
  have hnd : seed9List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 162 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 161 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 45) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 46 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge46 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 45) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 161 ≤ U) (hnd : ds.Nodup)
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

private lemma base10773_goodCov : GoodCov (10773 : ℕ).divisors 8541 := by
  have hchk : checkInsertChain 161 extra10List = true := by decide
  have hnd : extra10List.Nodup := by decide
  have hdisj : ∀ d ∈ extra10List, d ∉ seed9List.toFinset := by decide
  have hsum : 161 + extra10List.sum = 8541 := by decide
  have hcov := goodCov_chain seed9_goodCov (le_refl 161) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed9List.toFinset ∪ extra10List.toFinset ⊆ (10773 : ℕ).divisors := by
    have hall : (seed9List ++ extra10List).all (fun d => decide (10773 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed9List ++ extra10List := by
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

private lemma goodCov_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 47 * p + 44 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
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
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 46 + (s - 46) % p
      have hmod_lt : (s - 46) % p < p := Nat.mod_lt _ hppos
      have ht1 : 46 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 46 * p ≤ s - t := by omega
      have hq_lo : 46 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 46) - (s - 46) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 46) p
          have : (s - 46) - (s - 46) % p = p * ((s - 46) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge46 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge46 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 46 * p + B ≤ U) (e : ℕ) :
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
      have hsub_ge : 46 * p ≤ s - t := by omega
      have hq_lo : 46 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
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
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge46 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩

private def div133List : List ℕ := [1, 7]

private def res3Table : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 8)]

private lemma res3_cover :
    ∀ j < 3, ∃ s ≤ 8, s % 3 = j ∧ HasSum (133 : ℕ).divisors s := by
  have hchk : (List.range 3).all (fun j =>
      res3Table.any (fun p => decide (p.1 = j ∧ p.2 ≤ 8 ∧ p.2 % 3 = j) &&
        canMake div133List p.2)) = true := by
    decide +kernel
  have hnd : div133List.Nodup := by decide
  have hsub : div133List.toFinset ⊆ (133 : ℕ).divisors := by
    have hall : div133List.all (fun d => decide (133 % d = 0 ∧ d ≠ 0)) = true := by decide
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

private def div567List : List ℕ := [1, 3, 7, 9, 21, 27]

private def res19Table : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 21), (3, 3), (4, 4), (5, 24), (6, 25), (7, 7), (8, 8), (9, 9),
   (10, 10), (11, 11), (12, 12), (13, 13), (14, 33), (15, 34), (16, 16), (17, 17), (18, 37)]

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 37, s % 19 = j ∧ HasSum (567 : ℕ).divisors s := by
  have hchk : (List.range 19).all (fun j =>
      res19Table.any (fun p => decide (p.1 = j ∧ p.2 ≤ 37 ∧ p.2 % 19 = j) &&
        canMake div567List p.2)) = true := by
    decide +kernel
  have hnd : div567List.Nodup := by decide
  have hsub : div567List.toFinset ⊆ (567 : ℕ).divisors := by
    have hall : div567List.all (fun d => decide (567 % d = 0 ∧ d ≠ 0)) = true := by decide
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

/- ### Part 3: Pure-`ℕ` helpers for `Δ ∈ {2, 6, 14, 18, 42}`, 5-bit `gcd` mask, and exact bounds -/

private lemma delta_mul106_of_sigma_lt {n σ Δ : ℕ}
    (hΔ : σ = 2 * n + Δ) (h1 : σ * 106 < 2 * n * 107) : 106 * Δ < 2 * n := by
  omega

private lemma delta_le_of_mul_106_10773 {n U9 Δ : ℕ}
    (hU9 : 10773 * U9 = 8541 * n) (hΔ : 106 * Δ < 2 * n) :
    Δ ≤ U9 ∧ Δ < n := by
  omega

private lemma delta_mod4_eq_two {n σ Δ : ℕ}
    (h4σ : 4 ∣ σ) (hodd : Odd n) (hΔ : σ = 2 * n + Δ) :
    Δ % 4 = 2 := by
  rcases h4σ with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

private lemma eq_of_isGap_mod4 {Δ : ℕ}
    (hgap : isGap Δ = true) (hmod : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  omega

private lemma gcd_dvd_delta {M S n σ Δ : ℕ}
    (hM : M ∣ n) (hS : S ∣ σ) (hσ : σ = 2 * n + Δ) :
    Nat.gcd M S ∣ Δ := by
  have hg1 : Nat.gcd M S ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left M S) hM) 2
  have hg2 : Nat.gcd M S ∣ 2 * n + Δ := hσ ▸ dvd_trans (Nat.gcd_dvd_right M S) hS
  exact (Nat.dvd_add_right hg1).mp hg2

private def maskHas (mask Δ : ℕ) : Prop :=
  (Δ = 2 ∧ mask % 2 = 1) ∨ (Δ = 6 ∧ (mask / 2) % 2 = 1) ∨
    (Δ = 14 ∧ (mask / 4) % 2 = 1) ∨ (Δ = 18 ∧ (mask / 8) % 2 = 1) ∨
    (Δ = 42 ∧ (mask / 16) % 2 = 1)

private def filterMask (mask g : ℕ) : ℕ :=
  (if mask % 2 == 1 && 2 % g == 0 then 1 else 0) +
  (if (mask / 2) % 2 == 1 && 6 % g == 0 then 2 else 0) +
  (if (mask / 4) % 2 == 1 && 14 % g == 0 then 4 else 0) +
  (if (mask / 8) % 2 == 1 && 18 % g == 0 then 8 else 0) +
  (if (mask / 16) % 2 == 1 && 42 % g == 0 then 16 else 0)

private lemma maskHas_31 {Δ : ℕ} (h : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42) :
    maskHas 31 Δ := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [maskHas]

private lemma maskHas_ne_zero {mask Δ : ℕ} (h : maskHas mask Δ) : mask ≠ 0 := by
  rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

private lemma maskHas_bounds {mask Δ : ℕ} (h : maskHas mask Δ) : 0 < Δ ∧ Δ ≤ 42 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

private lemma maskHas_filterMask {mask g Δ : ℕ} (hm : maskHas mask Δ) (hg : g ∣ Δ) :
    maskHas (filterMask mask g) Δ := by
  have hmod : Δ % g = 0 := Nat.mod_eq_zero_of_dvd hg
  dsimp [filterMask]
  rcases hm with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · left
    refine ⟨rfl, ?_⟩
    have ha : (mask % 2 == 1 && 2 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; left
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 2) % 2 == 1 && 6 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; right; left
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 4) % 2 == 1 && 14 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; right; right; left
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 8) % 2 == 1 && 18 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; right; right; right
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 16) % 2 == 1 && 42 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega

private lemma bound_M3_S3_D3 {M3 S3 p4 a4 Δ : ℕ}
    (_hM3pos : 0 < M3) (ha4 : 1 ≤ a4) (hΔ : Δ ≤ 42)
    (hS3def : S3 < 2 * M3)
    (hnlt : M3 * p4 ^ a4 < LIMIT)
    (hσ : S3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ) :
    M3 * (S3 - 42) < (2 * M3 - S3) * LIMIT := by
  set D3 := 2 * M3 - S3
  have hge : p4 ^ a4 + 1 ≤ sigmaPE p4 a4 := sigmaPE_ge_pow_add_one ha4
  have h1 : S3 * (p4 ^ a4 + 1) ≤ S3 * sigmaPE p4 a4 := Nat.mul_le_mul_left S3 hge
  have h2 : S3 ≤ D3 * p4 ^ a4 + Δ := by
    have hD3 : D3 * p4 ^ a4 + S3 * p4 ^ a4 = 2 * M3 * p4 ^ a4 := by
      rw [← add_mul, show D3 + S3 = 2 * M3 by omega]
    have hmul : S3 * (p4 ^ a4 + 1) = S3 * p4 ^ a4 + S3 := by ring
    have hassoc : 2 * (M3 * p4 ^ a4) = 2 * M3 * p4 ^ a4 := by ring
    omega
  have h3 : S3 - 42 ≤ D3 * p4 ^ a4 := by omega
  have h4 : M3 * (S3 - 42) ≤ D3 * (M3 * p4 ^ a4) := by
    calc M3 * (S3 - 42) ≤ M3 * (D3 * p4 ^ a4) := Nat.mul_le_mul_left M3 h3
      _ = D3 * (M3 * p4 ^ a4) := by ring
  have hD3pos : 0 < D3 := by omega
  exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_left hnlt hD3pos)

private lemma bound_p3_quad {M2 S2 p3 a3 p4 a4 Δ : ℕ}
    (hM2pos : 0 < M2) (hp3 : 1 < p3) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (hΔ : Δ ≤ 42)
    (hS2def : S2 < 2 * M2)
    (hS3def : S2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3))
    (hnlt : M2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 * sigmaPE p4 a4 = 2 * (M2 * p3 ^ a3 * p4 ^ a4) + Δ) :
    S2 < (2 * M2 - S2) * p3 ∧
      M2 * p3 * (S2 * (p3 + 1) - 42) < ((2 * M2 - S2) * p3 - S2) * LIMIT := by
  set D2 := 2 * M2 - S2
  set M3 := M2 * p3 ^ a3
  set S3 := S2 * sigmaPE p3 a3
  have hM3pos : 0 < M3 := Nat.mul_pos hM2pos (Nat.pow_pos (by omega))
  have hM3 := bound_M3_S3_D3 hM3pos ha4 hΔ hS3def hnlt hσ
  have hp3_pow_pos : 0 < p3 ^ (a3 - 1) := Nat.pow_pos (by omega)
  have hpow_split : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
    conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ]
    ring
  have hsig_ge : (p3 + 1) * p3 ^ (a3 - 1) ≤ sigmaPE p3 a3 :=
    sigmaPE_ge_add_one_mul_pow_pred hp3 ha3
  have hS3_ge : S2 * (p3 + 1) * p3 ^ (a3 - 1) ≤ S3 := by
    calc S2 * (p3 + 1) * p3 ^ (a3 - 1) = S2 * ((p3 + 1) * p3 ^ (a3 - 1)) := by ring
      _ ≤ S2 * sigmaPE p3 a3 := Nat.mul_le_mul_left S2 hsig_ge
  have hD2_eq : D2 + S2 = 2 * M2 := by omega
  have hS2_lt : S2 < D2 * p3 := by
    have hlt1 : S2 * (p3 + 1) * p3 ^ (a3 - 1) < 2 * M2 * p3 * p3 ^ (a3 - 1) := by
      have h2M3 : 2 * M3 = 2 * M2 * p3 * p3 ^ (a3 - 1) := by
        dsimp [M3]; rw [hpow_split]; ring
      exact lt_of_le_of_lt hS3_ge (h2M3 ▸ hS3def)
    have hlt2 : S2 * (p3 + 1) < 2 * M2 * p3 := Nat.lt_of_mul_lt_mul_right hlt1
    have h1 : 2 * M2 * p3 = D2 * p3 + S2 * p3 := by rw [← hD2_eq]; ring
    have h2 : S2 * (p3 + 1) = S2 * p3 + S2 := by ring
    omega
  refine ⟨hS2_lt, ?_⟩
  have hD3_le : 2 * M3 - S3 ≤ (D2 * p3 - S2) * p3 ^ (a3 - 1) := by
    have h2M3 : 2 * M3 = (D2 * p3 + S2 * p3) * p3 ^ (a3 - 1) := by
      dsimp [M3]; rw [hpow_split, ← mul_assoc, ← mul_assoc, ← hD2_eq]; ring
    have hS2p : S2 * (p3 + 1) * p3 ^ (a3 - 1) = (S2 * p3 + S2) * p3 ^ (a3 - 1) := by ring
    have hdiff : (D2 * p3 - S2) * p3 ^ (a3 - 1) + (S2 * p3 + S2) * p3 ^ (a3 - 1) =
        (D2 * p3 + S2 * p3) * p3 ^ (a3 - 1) := by
      rw [← add_mul]
      have : D2 * p3 - S2 + (S2 * p3 + S2) = D2 * p3 + S2 * p3 := by omega
      rw [this]
    omega
  have hS3_sub_ge : (S2 * (p3 + 1) - 42) * p3 ^ (a3 - 1) ≤ S3 - 42 := by
    by_cases hle : 42 ≤ S2 * (p3 + 1)
    · have h42 : 42 ≤ 42 * p3 ^ (a3 - 1) := Nat.le_mul_of_pos_right 42 hp3_pow_pos
      have hmul : (S2 * (p3 + 1) - 42) * p3 ^ (a3 - 1) + 42 * p3 ^ (a3 - 1) =
          S2 * (p3 + 1) * p3 ^ (a3 - 1) := by rw [← add_mul, Nat.sub_add_cancel hle]
      omega
    · have h0 : S2 * (p3 + 1) - 42 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, zero_mul]
      exact Nat.zero_le _
  have hM3_ge : M2 * p3 ≤ M3 := by
    calc M2 * p3 ≤ M2 * p3 * p3 ^ (a3 - 1) := Nat.le_mul_of_pos_right (M2 * p3) hp3_pow_pos
      _ = M3 := by dsimp [M3]; rw [hpow_split]; ring
  have hchain : M2 * p3 * (S2 * (p3 + 1) - 42) * p3 ^ (a3 - 1) <
      (D2 * p3 - S2) * LIMIT * p3 ^ (a3 - 1) := by
    calc M2 * p3 * (S2 * (p3 + 1) - 42) * p3 ^ (a3 - 1)
        = (M2 * p3) * ((S2 * (p3 + 1) - 42) * p3 ^ (a3 - 1)) := by ring
      _ ≤ M3 * (S3 - 42) := Nat.mul_le_mul hM3_ge hS3_sub_ge
      _ < (2 * M3 - S3) * LIMIT := hM3
      _ ≤ ((D2 * p3 - S2) * p3 ^ (a3 - 1)) * LIMIT := Nat.mul_le_mul_right LIMIT hD3_le
      _ = (D2 * p3 - S2) * LIMIT * p3 ^ (a3 - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hchain

private lemma bound_4_M2_S2_sq {M2 S2 D2 p3 : ℕ}
    (hS2_ge : 42 ≤ S2) (hS2_lt : S2 < D2 * p3)
    (hquad : M2 * p3 * (S2 * (p3 + 1) - 42) < (D2 * p3 - S2) * LIMIT) :
    4 * M2 * S2 ^ 2 < D2 ^ 2 * LIMIT := by
  by_cases hM2z : M2 = 0
  · subst hM2z
    have hD2pos : 0 < D2 := by
      by_contra h0
      have : D2 = 0 := by omega
      subst this; simp at hS2_lt
    simp only [mul_zero, zero_mul]
    exact Nat.mul_pos (Nat.pow_pos hD2pos) (by norm_num [LIMIT])
  have hquad_z : (M2 : ℤ) * p3 * (S2 * (p3 + 1) - 42) < (D2 * p3 - S2) * LIMIT := by
    have h1 : 42 ≤ S2 * (p3 + 1) := le_trans hS2_ge (Nat.le_mul_of_pos_right S2 (by omega))
    zify [h1, hS2_lt.le] at hquad
    exact hquad
  have hsimp : (M2 : ℤ) * S2 * (p3 : ℤ) ^ 2 + S2 * LIMIT < D2 * LIMIT * p3 := by
    have hnonneg : (0 : ℤ) ≤ (M2 : ℤ) * p3 * (S2 - 42) := by
      have : (0 : ℤ) ≤ (S2 : ℤ) - 42 := by omega
      positivity
    nlinarith
  have hsq : 0 ≤ (2 * ((M2 : ℤ) * S2) * p3 - D2 * LIMIT) ^ 2 := sq_nonneg _
  have h4MS_pos : (0 : ℤ) < 4 * (M2 : ℤ) * S2 := by
    have : (0 : ℤ) < M2 := by omega
    have : (0 : ℤ) < S2 := by omega
    positivity
  have hmul := mul_lt_mul_of_pos_left hsimp h4MS_pos
  have hexp : (D2 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 - 4 * M2 * S2 ^ 2 * LIMIT =
      (2 * ((M2 : ℤ) * S2) * p3 - D2 * LIMIT) ^ 2 +
      (4 * M2 * S2 * (D2 * LIMIT * p3) - 4 * M2 * S2 * (M2 * S2 * p3 ^ 2 + S2 * LIMIT)) := by ring
  have h4 : 4 * (M2 : ℤ) * (S2 : ℤ) ^ 2 * LIMIT < (D2 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 := by
    linarith [hmul, hsq, hexp]
  have hLpos : (0 : ℤ) < (LIMIT : ℤ) := by norm_num [LIMIT]
  have hfin : 4 * (M2 : ℤ) * (S2 : ℤ) ^ 2 < (D2 : ℤ) ^ 2 * (LIMIT : ℤ) := by
    have h4' : 4 * (M2 : ℤ) * (S2 : ℤ) ^ 2 * LIMIT < (D2 : ℤ) ^ 2 * LIMIT * LIMIT := by
      simpa [pow_two, mul_assoc] using h4
    exact lt_of_mul_lt_mul_right h4' hLpos.le
  exact_mod_cast hfin

private lemma mod_eq_zero_a3_1_a4_1 {M2 S2 p3 p4 Δ : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_ge : 42 ≤ S2) (hΔ : Δ ≤ 42)
    (hS2_lt : S2 < (2 * M2 - S2) * p3) (hp3_lt : p3 < p4)
    (hσ : S2 * (p3 + 1) * (p4 + 1) = 2 * (M2 * p3 * p4) + Δ) :
    (2 * M2 * S2 - (2 * M2 - S2) * Δ) % ((2 * M2 - S2) * p3 - S2) = 0 := by
  set D2 := 2 * M2 - S2
  have hD2_eq : D2 + S2 = 2 * M2 := by omega
  have hS2_lt4 : S2 < D2 * p4 := lt_of_lt_of_le hS2_lt (Nat.mul_le_mul_left D2 hp3_lt.le)
  have hsub : D2 * Δ ≤ 2 * M2 * S2 := Nat.mul_le_mul (by omega) (by omega)
  have hfact : (D2 * p3 - S2) * (D2 * p4 - S2) = 2 * M2 * S2 - D2 * Δ := by
    have hz : (((D2 * p3 - S2) * (D2 * p4 - S2) : ℕ) : ℤ) =
        ((2 * M2 * S2 - D2 * Δ : ℕ) : ℤ) := by
      push_cast [hS2_lt.le, hS2_lt4.le, hsub]
      have hσz : (S2 : ℤ) * (p3 + 1) * (p4 + 1) = 2 * ((M2 : ℤ) * p3 * p4) + Δ := by
        exact_mod_cast hσ
      have hD2z : (D2 : ℤ) + S2 = 2 * M2 := by exact_mod_cast hD2_eq
      have hD2_sub : (D2 : ℤ) = 2 * M2 - S2 := by linarith [hD2z]
      rw [hD2_sub]
      have hkey : ((2 * (M2 : ℤ) - S2) * p3 - S2) * ((2 * M2 - S2) * p4 - S2) -
          (2 * M2 * S2 - (2 * M2 - S2) * Δ) =
          (2 * M2 - S2) * (2 * ((M2 : ℤ) * p3 * p4) + Δ - S2 * (p3 + 1) * (p4 + 1)) := by ring
      rw [hσz] at hkey
      linarith
    exact_mod_cast hz
  rw [← hfact, Nat.mul_mod_right]

private lemma unique_p4_ge2 {M3 S3 p4 a4 Δ : ℕ}
    (hS3def : S3 < 2 * M3) (hS3_gt : 42 < S3) (hp4 : 1 < p4) (ha4 : 2 ≤ a4)
    (hΔpos : 0 < Δ) (hΔ : Δ ≤ 42)
    (hσ : S3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ) :
    p4 = S3 / (2 * M3 - S3) + 1 := by
  set D3 := 2 * M3 - S3
  have hD3pos : 0 < D3 := by omega
  have hD3_eq : D3 + S3 = 2 * M3 := by omega
  have hupper : D3 * (p4 - 1) < S3 := by
    have hlt := sigmaPE_mul_pred_lt hp4 a4
    have hab : 2 * M3 * p4 ^ a4 < S3 * sigmaPE p4 a4 := by
      have : 2 * (M3 * p4 ^ a4) = 2 * M3 * p4 ^ a4 := by ring
      omega
    have h1 : 2 * M3 * p4 ^ a4 * (p4 - 1) < S3 * p4 ^ (a4 + 1) := by
      calc 2 * M3 * p4 ^ a4 * (p4 - 1)
          < S3 * sigmaPE p4 a4 * (p4 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = S3 * (sigmaPE p4 a4 * (p4 - 1)) := by ring
        _ < S3 * p4 ^ (a4 + 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hpow : p4 ^ (a4 + 1) = p4 * p4 ^ a4 := by rw [pow_succ]; ring
    have h2 : 2 * M3 * (p4 - 1) * p4 ^ a4 < S3 * p4 * p4 ^ a4 := by
      calc 2 * M3 * (p4 - 1) * p4 ^ a4 = 2 * M3 * p4 ^ a4 * (p4 - 1) := by ring
        _ < S3 * (p4 * p4 ^ a4) := hpow ▸ h1
        _ = S3 * p4 * p4 ^ a4 := by ring
    have h3 : 2 * M3 * (p4 - 1) < S3 * p4 := Nat.lt_of_mul_lt_mul_right h2
    have h4 : (D3 + S3) * (p4 - 1) = D3 * (p4 - 1) + S3 * (p4 - 1) := add_mul D3 S3 (p4 - 1)
    have h5 : S3 * (p4 - 1) + S3 = S3 * p4 := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p4)]
    rw [← hD3_eq] at h3
    omega
  have hlower : S3 < D3 * p4 := by
    have hge : 1 + p4 ^ (a4 - 1) + p4 ^ a4 ≤ sigmaPE p4 a4 := by
      cases a4 with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m =>
          simp only [sigmaPE, show m + 1 + 1 - 1 = m + 1 by omega]
          have hpos : 1 ≤ sigmaPE p4 m := sigmaPE_pos p4 m
          omega
    have h1 : S3 * (1 + p4 ^ (a4 - 1) + p4 ^ a4) ≤ 2 * M3 * p4 ^ a4 + Δ := by
      calc S3 * (1 + p4 ^ (a4 - 1) + p4 ^ a4)
          ≤ S3 * sigmaPE p4 a4 := Nat.mul_le_mul_left S3 hge
        _ = 2 * M3 * p4 ^ a4 + Δ := by rw [hσ]; ring
    by_contra hle
    have hDp : D3 * p4 ≤ S3 := Nat.le_of_not_lt hle
    have hpow : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
      conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ]
      ring
    have h2 : D3 * p4 ^ a4 ≤ S3 * p4 ^ (a4 - 1) := by
      calc D3 * p4 ^ a4 = (D3 * p4) * p4 ^ (a4 - 1) := by rw [hpow]; ring
        _ ≤ S3 * p4 ^ (a4 - 1) := Nat.mul_le_mul_right _ hDp
    have h3 : 2 * M3 * p4 ^ a4 = D3 * p4 ^ a4 + S3 * p4 ^ a4 := by
      rw [← add_mul, hD3_eq]
    have h4 : S3 * (1 + p4 ^ (a4 - 1) + p4 ^ a4) = S3 + S3 * p4 ^ (a4 - 1) + S3 * p4 ^ a4 := by ring
    omega
  have hdiv1 : S3 / D3 < p4 := (Nat.div_lt_iff_lt_mul hD3pos).mpr (by rw [mul_comm]; exact hlower)
  have hdiv2 : p4 - 1 ≤ S3 / D3 := (Nat.le_div_iff_mul_le hD3pos).mpr (by rw [mul_comm]; exact hupper.le)
  omega

/- ### Part 4: Zero-`Nat.sqrt`, 5-bit `gcd`-pruned 4-tail finite elimination certificate -/

private def notDiv89 (n : ℕ) : Bool :=
  n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 &&
  n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0 &&
  n % 37 != 0 && n % 41 != 0 && n % 43 != 0 && n % 47 != 0 && n % 53 != 0 &&
  n % 59 != 0 && n % 61 != 0 && n % 67 != 0 && n % 71 != 0 && n % 73 != 0 &&
  n % 79 != 0 && n % 83 != 0 && n % 89 != 0

private lemma notDiv89_of_prime_ge97 {p : ℕ} (hp : p.Prime) (hge : 97 ≤ p) :
    notDiv89 p = true := by
  have hnd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt hmod => by
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [notDiv89, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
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
  · exact hnd 47 (by decide) (by omega)
  · exact hnd 53 (by decide) (by omega)
  · exact hnd 59 (by decide) (by omega)
  · exact hnd 61 (by decide) (by omega)
  · exact hnd 67 (by decide) (by omega)
  · exact hnd 71 (by decide) (by omega)
  · exact hnd 73 (by decide) (by omega)
  · exact hnd 79 (by decide) (by omega)
  · exact hnd 83 (by decide) (by omega)
  · exact hnd 89 (by decide) (by omega)

private def checkMaskHit (mask lhs rhs : ℕ) : Bool :=
  (mask % 2 == 1 && lhs == rhs + 2) ||
  ((mask / 2) % 2 == 1 && lhs == rhs + 6) ||
  ((mask / 4) % 2 == 1 && lhs == rhs + 14) ||
  ((mask / 8) % 2 == 1 && lhs == rhs + 18) ||
  ((mask / 16) % 2 == 1 && lhs == rhs + 42)

private lemma checkMaskHit_of_eq {mask lhs rhs Δ : ℕ}
    (hm : maskHas mask Δ) (heq : lhs = rhs + Δ) :
    checkMaskHit mask lhs rhs = true := by
  simp only [checkMaskHit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hm with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, heq⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, heq⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨h1, heq⟩))
  · exact Or.inl (Or.inr ⟨h1, heq⟩)
  · exact Or.inr ⟨h1, heq⟩

private def checkA4Ge2Loop (M3 S3 p4 mask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M3 * pe)
  | f + 1, pe, se =>
    if LIMIT ≤ M3 * pe then true
    else if checkMaskHit mask (S3 * se) (2 * (M3 * pe)) then false
    else checkA4Ge2Loop M3 S3 p4 mask f (pe * p4) (se * p4 + 1)

private lemma checkA4Ge2Loop_sound {M3 S3 p4 mask : ℕ} (hp4 : 0 < p4) :
    ∀ {f k : ℕ},
      checkA4Ge2Loop M3 S3 p4 mask f (p4 ^ k) (sigmaPE p4 k) = true →
      ∀ {a4 Δ : ℕ}, k ≤ a4 → M3 * p4 ^ a4 < LIMIT → maskHas mask Δ →
        S3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a4 Δ hka hnlt _ _
    simp only [checkA4Ge2Loop, decide_eq_true_eq] at hchk
    have hle : p4 ^ k ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4 hka
    have := Nat.mul_le_mul_left M3 hle
    omega
  | succ f ih =>
    intro k hchk a4 Δ hka hnlt hmask hσ
    simp only [checkA4Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M3 * p4 ^ k
    · have hle : p4 ^ k ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4 hka
      have := Nat.mul_le_mul_left M3 hle
      omega
    rw [if_neg hlim] at hchk
    by_cases hhit : checkMaskHit mask (S3 * sigmaPE p4 k) (2 * (M3 * p4 ^ k)) = true
    · rw [if_pos hhit] at hchk; cases hchk
    rw [if_neg hhit] at hchk
    by_cases heq : a4 = k
    · subst heq
      exact hhit (checkMaskHit_of_eq hmask hσ)
    · have hstep_pe : p4 ^ k * p4 = p4 ^ (k + 1) := (pow_succ p4 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hchk
      exact ih hchk (by omega : k + 1 ≤ a4) hnlt hmask hσ

private def checkA4Ge2 (M3 S3 D3 p3 mask : ℕ) : Bool :=
  let p4 := S3 / D3 + 1
  if p4 < p3 + 2 || LIMIT ≤ M3 * p4 * p4 || !notDiv89 p4 then true
  else checkA4Ge2Loop M3 S3 p4 mask 5 (p4 * p4) (p4 * p4 + p4 + 1)

private lemma checkA4Ge2_sound {M3 S3 p3 p4 a4 Δ mask : ℕ}
    (hS3def : S3 < 2 * M3) (hS3_gt : 42 < S3) (hp4 : p4.Prime)
    (hp3_ge : 97 ≤ p3) (hp34 : p3 + 2 ≤ p4) (ha4 : 2 ≤ a4)
    (hmask : maskHas mask Δ)
    (hnlt : M3 * p4 ^ a4 < LIMIT)
    (hσ : S3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ)
    (hchk : checkA4Ge2 M3 S3 (2 * M3 - S3) p3 mask = true) : False := by
  have ⟨hΔpos, hΔle⟩ := maskHas_bounds hmask
  have hp4_eq : p4 = S3 / (2 * M3 - S3) + 1 :=
    unique_p4_ge2 hS3def hS3_gt hp4.one_lt ha4 hΔpos hΔle hσ
  have hnot89 : notDiv89 p4 = true := notDiv89_of_prime_ge97 hp4 (by omega)
  have hsq_lt : M3 * p4 * p4 < LIMIT := by
    have hpow : p4 ^ 2 ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos ha4
    calc M3 * p4 * p4 = M3 * p4 ^ 2 := by ring
      _ ≤ M3 * p4 ^ a4 := Nat.mul_le_mul_left M3 hpow
      _ < LIMIT := hnlt
  simp only [checkA4Ge2, ← hp4_eq] at hchk
  have hnskip : ¬ (decide (p4 < p3 + 2) || decide (LIMIT ≤ M3 * p4 * p4) || !notDiv89 p4) = true := by
    simp only [hnot89, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hnskip] at hchk
  have hse : p4 * p4 + p4 + 1 = sigmaPE p4 2 := by simp [sigmaPE]; ring
  have hpe : p4 * p4 = p4 ^ 2 := by ring
  rw [hse, hpe] at hchk
  exact checkA4Ge2Loop_sound hp4.pos hchk ha4 hnlt hmask hσ

private def checkOneDeltaA4Eq1 (M3 S3 D3 p3 dlt : ℕ) : Bool :=
  if S3 ≤ dlt || (S3 - dlt) % D3 != 0 then true
  else
    let p4 := (S3 - dlt) / D3
    p4 < p3 + 2 || LIMIT ≤ M3 * p4 || !notDiv89 p4

private lemma checkOneDeltaA4Eq1_sound {M3 S3 p3 p4 dlt : ℕ}
    (hS3def : S3 < 2 * M3) (hS3_gt : dlt < S3) (hp4 : p4.Prime)
    (hp3_ge : 97 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hnlt : M3 * p4 < LIMIT)
    (hσ : S3 * (p4 + 1) = 2 * (M3 * p4) + dlt)
    (hchk : checkOneDeltaA4Eq1 M3 S3 (2 * M3 - S3) p3 dlt = true) : False := by
  set D3 := 2 * M3 - S3
  have hD3pos : 0 < D3 := by omega
  have hD3_eq : D3 * p4 = S3 - dlt := by
    have h1 : D3 * p4 + S3 * p4 = 2 * M3 * p4 := by
      rw [← add_mul, show D3 + S3 = 2 * M3 by omega]
    have h2 : S3 * (p4 + 1) = S3 * p4 + S3 := by ring
    have h3 : 2 * (M3 * p4) = 2 * M3 * p4 := by ring
    omega
  have hmod : (S3 - dlt) % D3 = 0 := by rw [← hD3_eq, Nat.mul_mod_right]
  have hdiv : (S3 - dlt) / D3 = p4 := by rw [← hD3_eq, Nat.mul_div_cancel_left p4 hD3pos]
  have hnot89 : notDiv89 p4 = true := notDiv89_of_prime_ge97 hp4 (by omega)
  simp only [checkOneDeltaA4Eq1] at hchk
  have hnskip : ¬ (decide (S3 ≤ dlt) || (S3 - dlt) % D3 != 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, hmod]
    omega
  rw [if_neg hnskip, hdiv] at hchk
  simp only [hnot89, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hchk
  omega

private def checkMaskA4Eq1 (M3 S3 D3 p3 mask : ℕ) : Bool :=
  (mask % 2 == 0 || checkOneDeltaA4Eq1 M3 S3 D3 p3 2) &&
  ((mask / 2) % 2 == 0 || checkOneDeltaA4Eq1 M3 S3 D3 p3 6) &&
  ((mask / 4) % 2 == 0 || checkOneDeltaA4Eq1 M3 S3 D3 p3 14) &&
  ((mask / 8) % 2 == 0 || checkOneDeltaA4Eq1 M3 S3 D3 p3 18) &&
  ((mask / 16) % 2 == 0 || checkOneDeltaA4Eq1 M3 S3 D3 p3 42)

private lemma checkMaskA4Eq1_sound {M3 S3 p3 p4 Δ mask : ℕ}
    (hS3def : S3 < 2 * M3) (hS3_gt : 42 < S3) (hp4 : p4.Prime)
    (hp3_ge : 97 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hmask : maskHas mask Δ)
    (hnlt : M3 * p4 < LIMIT)
    (hσ : S3 * (p4 + 1) = 2 * (M3 * p4) + Δ)
    (hchk : checkMaskA4Eq1 M3 S3 (2 * M3 - S3) p3 mask = true) : False := by
  simp only [checkMaskA4Eq1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨h2, h6⟩, h14⟩, h18⟩, h42⟩
  rcases hmask with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases h2 with h0 | hc; · omega
    exact checkOneDeltaA4Eq1_sound hS3def (by omega) hp4 hp3_ge hp34 hnlt hσ hc
  · rcases h6 with h0 | hc; · omega
    exact checkOneDeltaA4Eq1_sound hS3def (by omega) hp4 hp3_ge hp34 hnlt hσ hc
  · rcases h14 with h0 | hc; · omega
    exact checkOneDeltaA4Eq1_sound hS3def (by omega) hp4 hp3_ge hp34 hnlt hσ hc
  · rcases h18 with h0 | hc; · omega
    exact checkOneDeltaA4Eq1_sound hS3def (by omega) hp4 hp3_ge hp34 hnlt hσ hc
  · rcases h42 with h0 | hc; · omega
    exact checkOneDeltaA4Eq1_sound hS3def (by omega) hp4 hp3_ge hp34 hnlt hσ hc

private def checkA3Ge2Loop (M2 S2 p3 mask2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe3, _ => decide (LIMIT ≤ M2 * pe3 * (p3 + 2))
  | f + 1, pe3, se3 =>
    let M3 := M2 * pe3
    if LIMIT ≤ M3 * (p3 + 2) then true
    else
      let S3 := S2 * se3
      if 2 * M3 ≤ S3 then true
      else
        let mask3 := filterMask mask2 (Nat.gcd M3 S3)
        let ok :=
          if mask3 == 0 then true
          else
            let D3 := 2 * M3 - S3
            checkMaskA4Eq1 M3 S3 D3 p3 mask3 && checkA4Ge2 M3 S3 D3 p3 mask3
        ok && checkA3Ge2Loop M2 S2 p3 mask2 f (pe3 * p3) (se3 * p3 + 1)

private lemma checkA3Ge2Loop_sound {M2 S2 p3 mask2 : ℕ}
    (hS2_gt : 42 < S2) (hp3 : p3.Prime) (hp3_ge : 97 ≤ p3) :
    ∀ {f k : ℕ},
      checkA3Ge2Loop M2 S2 p3 mask2 f (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ {a3 p4 a4 Δ : ℕ}, k ≤ a3 → p4.Prime → p3 + 2 ≤ p4 → 1 ≤ a4 →
        maskHas mask2 Δ →
        S2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3) →
        M2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        S2 * sigmaPE p3 a3 * sigmaPE p4 a4 = 2 * (M2 * p3 ^ a3 * p4 ^ a4) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a3 p4 a4 Δ hka hp4 hp34 ha4 _ _ hnlt _
    simp only [checkA3Ge2Loop, decide_eq_true_eq] at hchk
    have hpow : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos hka
    have hp4_ge : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (base_le_pow hp4.pos ha4)
    have hle : M2 * p3 ^ k * (p3 + 2) ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M2 hpow) hp4_ge
    omega
  | succ f ih =>
    intro k hchk a3 p4 a4 Δ hka hp4 hp34 ha4 hmask2 hS3def hnlt hσ
    simp only [checkA3Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M2 * p3 ^ k * (p3 + 2)
    · have hpow : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos hka
      have hp4_ge : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (base_le_pow hp4.pos ha4)
      have hle : M2 * p3 ^ k * (p3 + 2) ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 hpow) hp4_ge
      omega
    rw [if_neg hlim] at hchk
    by_cases hdef : 2 * (M2 * p3 ^ k) ≤ S2 * sigmaPE p3 k
    · have hratio : sigmaPE p3 k * p3 ^ a3 ≤ sigmaPE p3 a3 * p3 ^ k :=
        sigmaPE_ratio_mono hp3.one_lt hka
      have h1 : 2 * (M2 * p3 ^ a3) * p3 ^ k ≤ S2 * sigmaPE p3 a3 * p3 ^ k := by
        calc 2 * (M2 * p3 ^ a3) * p3 ^ k
            = (2 * (M2 * p3 ^ k)) * p3 ^ a3 := by ring
          _ ≤ (S2 * sigmaPE p3 k) * p3 ^ a3 := Nat.mul_le_mul_right _ hdef
          _ = S2 * (sigmaPE p3 k * p3 ^ a3) := by ring
          _ ≤ S2 * (sigmaPE p3 a3 * p3 ^ k) := Nat.mul_le_mul_left S2 hratio
          _ = S2 * sigmaPE p3 a3 * p3 ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp3.pos)
      omega
    rw [if_neg hdef] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases heq : a3 = k
    · subst heq
      set M3 := M2 * p3 ^ a3
      set S3 := S2 * sigmaPE p3 a3
      have hgcd : Nat.gcd M3 S3 ∣ Δ :=
        gcd_dvd_delta (dvd_mul_right M3 (p4 ^ a4)) (dvd_mul_right S3 (sigmaPE p4 a4)) hσ
      have hmask3 : maskHas (filterMask mask2 (Nat.gcd M3 S3)) Δ :=
        maskHas_filterMask hmask2 hgcd
      have hne0 : (filterMask mask2 (Nat.gcd M3 S3) == 0) = false :=
        beq_false_of_ne (maskHas_ne_zero hmask3)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hS3_gt : 42 < S3 := lt_of_lt_of_le hS2_gt
        (Nat.le_mul_of_pos_right S2 (sigmaPE_pos p3 a3))
      by_cases ha4_1 : a4 = 1
      · subst ha4_1
        rw [pow_one] at hnlt
        rw [pow_one, sigmaPE_one] at hσ
        exact checkMaskA4Eq1_sound hS3def hS3_gt hp4 hp3_ge hp34 hmask3 hnlt hσ hok.1
      · exact checkA4Ge2_sound hS3def hS3_gt hp4 hp3_ge hp34 (by omega) hmask3 hnlt hσ hok.2
    · have hstep_pe : p3 ^ k * p3 = p3 ^ (k + 1) := (pow_succ p3 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a3) hp4 hp34 ha4 hmask2 hS3def hnlt hσ

private def checkMaskMod (mask M2 S2 D2 d : ℕ) : Bool :=
  (mask % 2 == 0 || (2 * M2 * S2 - D2 * 2) % d != 0) &&
  ((mask / 2) % 2 == 0 || (2 * M2 * S2 - D2 * 6) % d != 0) &&
  ((mask / 4) % 2 == 0 || (2 * M2 * S2 - D2 * 14) % d != 0) &&
  ((mask / 8) % 2 == 0 || (2 * M2 * S2 - D2 * 18) % d != 0) &&
  ((mask / 16) % 2 == 0 || (2 * M2 * S2 - D2 * 42) % d != 0)

private lemma checkMaskMod_sound {M2 S2 p3 p4 Δ mask : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_ge : 42 ≤ S2)
    (hS2_lt : S2 < (2 * M2 - S2) * p3) (hp34 : p3 < p4)
    (hmask : maskHas mask Δ)
    (hσ : S2 * (p3 + 1) * (p4 + 1) = 2 * (M2 * p3 * p4) + Δ)
    (hchk : checkMaskMod mask M2 S2 (2 * M2 - S2) ((2 * M2 - S2) * p3 - S2) = true) : False := by
  simp only [checkMaskMod, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨h2, h6⟩, h14⟩, h18⟩, h42⟩
  rcases hmask with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases h2 with h0 | hc; · omega
    exact hc (mod_eq_zero_a3_1_a4_1 hS2def hS2_ge (by omega) hS2_lt hp34 hσ)
  · rcases h6 with h0 | hc; · omega
    exact hc (mod_eq_zero_a3_1_a4_1 hS2def hS2_ge (by omega) hS2_lt hp34 hσ)
  · rcases h14 with h0 | hc; · omega
    exact hc (mod_eq_zero_a3_1_a4_1 hS2def hS2_ge (by omega) hS2_lt hp34 hσ)
  · rcases h18 with h0 | hc; · omega
    exact hc (mod_eq_zero_a3_1_a4_1 hS2def hS2_ge (by omega) hS2_lt hp34 hσ)
  · rcases h42 with h0 | hc; · omega
    exact hc (mod_eq_zero_a3_1_a4_1 hS2def hS2_ge (by omega) hS2_lt hp34 hσ)

private def checkP3Body (M2 S2 D2 mask2 p3 d : ℕ) : Bool :=
  if !notDiv89 p3 then true
  else
    let M3 := M2 * p3
    let S3 := S2 * (p3 + 1)
    let mask3 := filterMask mask2 (Nat.gcd M3 S3)
    let ok1 :=
      if mask3 == 0 then true
      else
        checkMaskMod mask3 M2 S2 D2 d &&
          (if LIMIT ≤ M3 * p3 * p3 then true else checkA4Ge2 M3 S3 d p3 mask3)
    ok1 && (if LIMIT ≤ M2 * p3 * p3 * (p3 + 2) then true
      else checkA3Ge2Loop M2 S2 p3 mask2 5 (p3 * p3) (p3 * p3 + p3 + 1))

private lemma checkP3Body_sound {M2 S2 p3 a3 p4 a4 Δ mask2 : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 42 < S2)
    (hp3 : p3.Prime) (hp3_ge : 97 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4 : p4.Prime) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hS2_lt : S2 < (2 * M2 - S2) * p3)
    (hS3def : S2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3))
    (hmask2 : maskHas mask2 Δ)
    (hnlt : M2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 * sigmaPE p4 a4 = 2 * (M2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hchk : checkP3Body M2 S2 (2 * M2 - S2) mask2 p3 ((2 * M2 - S2) * p3 - S2) = true) :
    False := by
  have hnot89 : notDiv89 p3 = true := notDiv89_of_prime_ge97 hp3 hp3_ge
  simp only [checkP3Body, hnot89, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hge2⟩
  set D2 := 2 * M2 - S2
  set d := D2 * p3 - S2
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    rw [pow_one] at hnlt
    rw [pow_one, sigmaPE_one] at hS3def hσ
    set M3 := M2 * p3
    set S3 := S2 * (p3 + 1)
    have hgcd : Nat.gcd M3 S3 ∣ Δ :=
      gcd_dvd_delta (dvd_mul_right M3 (p4 ^ a4)) (dvd_mul_right S3 (sigmaPE p4 a4)) hσ
    have hmask3 : maskHas (filterMask mask2 (Nat.gcd M3 S3)) Δ :=
      maskHas_filterMask hmask2 hgcd
    have hne0 : (filterMask mask2 (Nat.gcd M3 S3) == 0) = false :=
      beq_false_of_ne (maskHas_ne_zero hmask3)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok1
    rcases hok1 with ⟨hmod, ha4ge2⟩
    by_cases ha4_1 : a4 = 1
    · subst ha4_1
      rw [pow_one, sigmaPE_one] at hσ
      exact checkMaskMod_sound hS2def hS2_gt.le hS2_lt (by omega) hmask3 hσ hmod
    · have hcube : M3 * p3 * p3 < LIMIT := by
        have hp4_sq : p3 * p3 ≤ p4 ^ a4 := by
          calc p3 * p3 = p3 ^ 2 := by ring
            _ ≤ p4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ p4 ^ a4 := Nat.pow_le_pow_right hp4.pos (by omega)
        calc M3 * p3 * p3 = M3 * (p3 * p3) := by ring
          _ ≤ M3 * p4 ^ a4 := Nat.mul_le_mul_left M3 hp4_sq
          _ < LIMIT := hnlt
      rw [if_neg (by omega : ¬ LIMIT ≤ M3 * p3 * p3)] at ha4ge2
      have hS3_gt : 42 < S3 := lt_of_lt_of_le hS2_gt (Nat.le_mul_of_pos_right S2 (by omega))
      have hd_eq : 2 * M3 - S3 = d := by
        have hD2_eq : D2 + S2 = 2 * M2 := by omega
        have h1 : 2 * M3 = D2 * p3 + S2 * p3 := by dsimp [M3]; rw [← mul_assoc, ← hD2_eq]; ring
        have h2 : S3 = S2 * p3 + S2 := by dsimp [S3]; ring
        dsimp [d]; omega
      rw [← hd_eq] at ha4ge2
      exact checkA4Ge2_sound hS3def hS3_gt hp4 hp3_ge hp34 (by omega) hmask3 hnlt hσ ha4ge2
  · have hcube : M2 * p3 * p3 * (p3 + 2) < LIMIT := by
      have hp3_sq : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos (by omega)
      have hp4_ge : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (base_le_pow hp4.pos ha4)
      calc M2 * p3 * p3 * (p3 + 2) = M2 * p3 ^ 2 * (p3 + 2) := by ring
        _ ≤ M2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp3_sq) hp4_ge
        _ < LIMIT := hnlt
    rw [if_neg (by omega : ¬ LIMIT ≤ M2 * p3 * p3 * (p3 + 2))] at hge2
    have hse : p3 * p3 + p3 + 1 = sigmaPE p3 2 := by simp [sigmaPE]; ring
    have hpe : p3 * p3 = p3 ^ 2 := by ring
    rw [hse, hpe] at hge2
    exact checkA3Ge2Loop_sound hS2_gt hp3 hp3_ge hge2 (by omega : 2 ≤ a3) hp4 hp34 ha4
      hmask2 hS3def hnlt hσ

private def checkP3Linear (M2 S2 D2 stepD mask2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p3, d =>
    if LIMIT ≤ M2 * p3 * (p3 + 2) then true
    else checkP3Body M2 S2 D2 mask2 p3 d &&
      checkP3Linear M2 S2 D2 stepD mask2 f (p3 + 2) (d + stepD)

private lemma checkP3Linear_sound {M2 S2 D2 mask2 : ℕ} :
    ∀ {f p30 d0 k : ℕ},
      checkP3Linear M2 S2 D2 (2 * D2) mask2 f p30 d0 = true →
      k < f →
      M2 * (p30 + 2 * k) * (p30 + 2 * k + 2) < LIMIT →
      checkP3Body M2 S2 D2 mask2 (p30 + 2 * k) (d0 + 2 * D2 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ _ hk _; omega
  | succ f ih =>
    intro p30 d0 k hchk hk hlt
    simp only [checkP3Linear] at hchk
    by_cases hlim : LIMIT ≤ M2 * p30 * (p30 + 2)
    · have hle : M2 * p30 * (p30 + 2) ≤ M2 * (p30 + 2 * k) * (p30 + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 (by omega)) (by omega)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p30 + 2 + 2 * k' = p30 + 2 * (k' + 1) := by ring
      have hd : d0 + 2 * D2 + 2 * D2 * k' = d0 + 2 * D2 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkP3Tree (M2 S2 D2 stepD mask2 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, len, p3, d => checkP3Linear M2 S2 D2 stepD mask2 len p3 d
  | depth + 1, len, p3, d =>
    if LIMIT ≤ M2 * p3 * (p3 + 2) then true
    else if len ≤ 64 then checkP3Linear M2 S2 D2 stepD mask2 len p3 d
    else
      let half := len / 2
      checkP3Tree M2 S2 D2 stepD mask2 depth half p3 d &&
        checkP3Tree M2 S2 D2 stepD mask2 depth (len - half) (p3 + 2 * half) (d + stepD * half)

private lemma checkP3Tree_sound {M2 S2 D2 mask2 : ℕ} :
    ∀ {depth len p30 d0 k : ℕ},
      checkP3Tree M2 S2 D2 (2 * D2) mask2 depth len p30 d0 = true →
      k < len →
      M2 * (p30 + 2 * k) * (p30 + 2 * k + 2) < LIMIT →
      checkP3Body M2 S2 D2 mask2 (p30 + 2 * k) (d0 + 2 * D2 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p30 d0 k hchk hk hlt
    exact checkP3Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p30 d0 k hchk hk hlt
    simp only [checkP3Tree] at hchk
    by_cases hlim : LIMIT ≤ M2 * p30 * (p30 + 2)
    · have hle : M2 * p30 * (p30 + 2) ≤ M2 * (p30 + 2 * k) * (p30 + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 (by omega)) (by omega)
      omega
    rw [if_neg hlim] at hchk
    by_cases hle64 : len ≤ 64
    · rw [if_pos hle64] at hchk
      exact checkP3Linear_sound hchk hk hlt
    rw [if_neg hle64, Bool.and_eq_true] at hchk
    set half := len / 2
    by_cases hkh : k < half
    · exact ih hchk.1 hkh hlt
    · have hp : p30 + 2 * half + 2 * (k - half) = p30 + 2 * k := by omega
      have hd : d0 + 2 * D2 * half + 2 * D2 * (k - half) = d0 + 2 * D2 * k := by
        rw [add_assoc, ← mul_add, Nat.add_sub_cancel' (by omega)]
      have hih := ih hchk.2 (by omega : k - half < len - half) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkA2Loop (M1 S1 p2 mask1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe2, _ => decide (LIMIT ≤ M1 * pe2 * (p2 + 2) * (p2 + 4))
  | f + 1, pe2, se2 =>
    let M2 := M1 * pe2
    if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) then true
    else
      let S2 := S1 * se2
      if 2 * M2 ≤ S2 then true
      else
        let mask2 := filterMask mask1 (Nat.gcd M2 S2)
        let ok :=
          if mask2 == 0 then true
          else
            let D2 := 2 * M2 - S2
            if D2 * D2 * LIMIT ≤ 4 * M2 * S2 * S2 then true
            else
              let loRaw := max (p2 + 2) (S2 / D2 + 1)
              let p3Start := if loRaw % 2 == 0 then loRaw + 1 else loRaw
              let p3Hi := (4 * M2) / D2
              if p3Hi < p3Start then true
              else
                let len := (p3Hi - p3Start) / 2 + 1
                checkP3Tree M2 S2 D2 (2 * D2) mask2 12 len p3Start (D2 * p3Start - S2)
        ok && checkA2Loop M1 S1 p2 mask1 f (pe2 * p2) (se2 * p2 + 1)

private lemma checkA2Loop_sound {M1 S1 p2 mask1 : ℕ}
    (hM1pos : 0 < M1) (hS1_gt : 42 < S1) (hp2 : p2.Prime) (hp2_ge : 97 ≤ p2) :
    ∀ {f k : ℕ},
      checkA2Loop M1 S1 p2 mask1 f (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ {a2 p3 a3 p4 a4 Δ : ℕ}, k ≤ a2 →
        p3.Prime → Odd p3 → p2 + 2 ≤ p3 → 1 ≤ a3 →
        p4.Prime → p3 + 2 ≤ p4 → 1 ≤ a4 →
        maskHas mask1 Δ →
        S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2) →
        S1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (M1 * p2 ^ a2 * p3 ^ a3) →
        M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
          2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a2 p3 a3 p4 a4 Δ hka hp3 _ hp23 ha3 hp4 hp34 ha4 _ _ _ hnlt _
    simp only [checkA2Loop, decide_eq_true_eq] at hchk
    have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
    have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
    have hp4_ge : p2 + 4 ≤ p4 ^ a4 := le_trans (by omega : p2 + 4 ≤ p4) (base_le_pow hp4.pos ha4)
    have hle : M1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge) hp4_ge
    omega
  | succ f ih =>
    intro k hchk a2 p3 a3 p4 a4 Δ hka hp3 hp3_odd hp23 ha3 hp4 hp34 ha4 hmask1 hS2def hS3def hnlt hσ
    simp only [checkA2Loop] at hchk
    by_cases hlim : LIMIT ≤ M1 * p2 ^ k * (p2 + 2) * (p2 + 4)
    · have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
      have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
      have hp4_ge : p2 + 4 ≤ p4 ^ a4 := le_trans (by omega : p2 + 4 ≤ p4) (base_le_pow hp4.pos ha4)
      have hle : M1 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge) hp4_ge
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
      set D2 := 2 * M2 - S2
      have hM2pos : 0 < M2 := Nat.mul_pos hM1pos (Nat.pow_pos hp2.pos)
      have hS2_gt : 42 < S2 := lt_of_lt_of_le hS1_gt (Nat.le_mul_of_pos_right S1 (sigmaPE_pos p2 a2))
      have hM2_dvd : M2 ∣ M2 * p3 ^ a3 * p4 ^ a4 := dvd_mul_of_dvd_left (dvd_mul_right M2 _) _
      have hS2_dvd : S2 ∣ S2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
        dvd_mul_of_dvd_left (dvd_mul_right S2 _) _
      have hgcd : Nat.gcd M2 S2 ∣ Δ := gcd_dvd_delta hM2_dvd hS2_dvd hσ
      have hmask2 : maskHas (filterMask mask1 (Nat.gcd M2 S2)) Δ := maskHas_filterMask hmask1 hgcd
      have hne0 : (filterMask mask1 (Nat.gcd M2 S2) == 0) = false :=
        beq_false_of_ne (maskHas_ne_zero hmask2)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hΔpos, hΔle⟩ := maskHas_bounds hmask2
      have ⟨hS2_lt, hquad⟩ := bound_p3_quad hM2pos hp3.one_lt ha3 ha4 hΔle hS2def hS3def hnlt hσ
      have h4sq := bound_4_M2_S2_sq hS2_gt.le hS2_lt hquad
      have h4sq' : 4 * M2 * S2 * S2 < D2 * D2 * LIMIT := by
        simpa [pow_two, mul_assoc] using h4sq
      rw [if_neg (by omega : ¬ D2 * D2 * LIMIT ≤ 4 * M2 * S2 * S2)] at hok
      have hD2pos : 0 < D2 := by omega
      have hab_n : 2 * (M2 * p3 ^ a3 * p4 ^ a4) < S2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
      have hp3_cap : D2 * p3 < 4 * M2 :=
        p3_cap_of_abundant2 (by omega) hS2def hp3.one_lt (by omega) hab_n
      have hp3_le_hi : p3 ≤ (4 * M2) / D2 :=
        (Nat.le_div_iff_mul_le hD2pos).mpr (by rw [mul_comm]; exact hp3_cap.le)
      have hp3_ge_div : S2 / D2 + 1 ≤ p3 := by
        have hlt : S2 / D2 < p3 := (Nat.div_lt_iff_lt_mul hD2pos).mpr (by rw [mul_comm]; exact hS2_lt)
        omega
      set loRaw := max (p2 + 2) (S2 / D2 + 1)
      set p3Start := if loRaw % 2 == 0 then loRaw + 1 else loRaw
      have hp3_odd_mod : p3 % 2 = 1 := Nat.odd_iff.mp hp3_odd
      have hp3Start_odd : p3Start % 2 = 1 := by
        dsimp [p3Start]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
      have hp3_ge_start : p3Start ≤ p3 := by
        have hlo : loRaw ≤ p3 := max_le hp23 hp3_ge_div
        dsimp [p3Start]; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
      rw [if_neg (by omega : ¬ (4 * M2) / D2 < p3Start)] at hok
      set idx := (p3 - p3Start) / 2
      have hp3_eq : p3Start + 2 * idx = p3 := by omega
      have hidx_lt : idx < ((4 * M2) / D2 - p3Start) / 2 + 1 := by omega
      have hS2_lt_start : S2 < D2 * p3Start := by
        have hge : S2 / D2 + 1 ≤ p3Start := by
          have : S2 / D2 + 1 ≤ loRaw := le_max_right _ _
          dsimp [p3Start]; split_ifs <;> omega
        have h1 : S2 < D2 * (S2 / D2 + 1) := by
          have := Nat.div_add_mod S2 D2
          have := Nat.mod_lt S2 hD2pos
          rw [mul_add_one]; omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left D2 hge)
      have hd_eq : D2 * p3Start - S2 + 2 * D2 * idx = D2 * p3 - S2 := by
        have hmul : D2 * p3 = D2 * p3Start + 2 * D2 * idx := by rw [← hp3_eq]; ring
        omega
      have hp3_lim : M2 * (p3Start + 2 * idx) * (p3Start + 2 * idx + 2) < LIMIT := by
        rw [hp3_eq]
        have hp3_ge1 : p3 ≤ p3 ^ a3 := base_le_pow hp3.pos ha3
        have hp4_ge : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 (base_le_pow hp4.pos ha4)
        calc M2 * p3 * (p3 + 2) ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp3_ge1) hp4_ge
          _ < LIMIT := hnlt
      have hbody := checkP3Tree_sound hok hidx_lt hp3_lim
      rw [hp3_eq, hd_eq] at hbody
      exact checkP3Body_sound hS2def hS2_gt hp3 (by omega) ha3 hp4 hp34 ha4 hS2_lt hS3def
        hmask2 hnlt hσ hbody
    · have hstep_pe : p2 ^ k * p2 = p2 ^ (k + 1) := (pow_succ p2 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a2) hp3 hp3_odd hp23 ha3 hp4 hp34 ha4 hmask1 hS2def hS3def hnlt hσ

private def checkP2Body (M1 S1 mask1 p2 : ℕ) : Bool :=
  if !notDiv89 p2 then true
  else checkA2Loop M1 S1 p2 mask1 5 p2 (p2 + 1)

private def checkP2Linear (M1 S1 mask1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, p2 =>
    if LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) then true
    else checkP2Body M1 S1 mask1 p2 && checkP2Linear M1 S1 mask1 f (p2 + 2)

private lemma checkP2Linear_sound {M1 S1 mask1 : ℕ} :
    ∀ {f p20 k : ℕ},
      checkP2Linear M1 S1 mask1 f p20 = true →
      k < f →
      M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) * (p20 + 2 * k + 4) < LIMIT →
      checkP2Body M1 S1 mask1 (p20 + 2 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ hk _; omega
  | succ f ih =>
    intro p20 k hchk hk hlt
    simp only [checkP2Linear] at hchk
    by_cases hlim : LIMIT ≤ M1 * p20 * (p20 + 2) * (p20 + 4)
    · have hle : M1 * p20 * (p20 + 2) * (p20 + 4) ≤
          M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) * (p20 + 2 * k + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 (by omega)) (by omega)) (by omega)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p20 + 2 + 2 * k' = p20 + 2 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp] at hih

private def checkP2Tree (M1 S1 mask1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, len, p2 => checkP2Linear M1 S1 mask1 len p2
  | depth + 1, len, p2 =>
    if LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) then true
    else if len ≤ 64 then checkP2Linear M1 S1 mask1 len p2
    else
      let half := len / 2
      checkP2Tree M1 S1 mask1 depth half p2 &&
        checkP2Tree M1 S1 mask1 depth (len - half) (p2 + 2 * half)

private lemma checkP2Tree_sound {M1 S1 mask1 : ℕ} :
    ∀ {depth len p20 k : ℕ},
      checkP2Tree M1 S1 mask1 depth len p20 = true →
      k < len →
      M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) * (p20 + 2 * k + 4) < LIMIT →
      checkP2Body M1 S1 mask1 (p20 + 2 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p20 k hchk hk hlt
    exact checkP2Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p20 k hchk hk hlt
    simp only [checkP2Tree] at hchk
    by_cases hlim : LIMIT ≤ M1 * p20 * (p20 + 2) * (p20 + 4)
    · have hle : M1 * p20 * (p20 + 2) * (p20 + 4) ≤
          M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) * (p20 + 2 * k + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 (by omega)) (by omega)) (by omega)
      omega
    rw [if_neg hlim] at hchk
    by_cases hle64 : len ≤ 64
    · rw [if_pos hle64] at hchk
      exact checkP2Linear_sound hchk hk hlt
    rw [if_neg hle64, Bool.and_eq_true] at hchk
    set half := len / 2
    by_cases hkh : k < half
    · exact ih hchk.1 hkh hlt
    · have hp : p20 + 2 * half + 2 * (k - half) = p20 + 2 * k := by omega
      have hih := ih hchk.2 (by omega : k - half < len - half) (by rw [hp]; exact hlt)
      rwa [hp] at hih

private def checkA1Loop (M S p1 mask0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe1, _ => decide (LIMIT ≤ M * pe1 * (p1 + 2) * (p1 + 4) * (p1 + 6))
  | f + 1, pe1, se1 =>
    let M1 := M * pe1
    if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else
      let S1 := S * se1
      if 2 * M1 ≤ S1 then true
      else
        let mask1 := filterMask mask0 (Nat.gcd M1 S1)
        let ok :=
          if mask1 == 0 then true
          else
            let D1 := 2 * M1 - S1
            let p2Hi := (6 * M1) / D1
            if p2Hi < p1 + 2 then true
            else
              let len := (p2Hi - (p1 + 2)) / 2 + 1
              checkP2Tree M1 S1 mask1 10 len (p1 + 2)
        ok && checkA1Loop M S p1 mask0 f (pe1 * p1) (se1 * p1 + 1)

private lemma checkA1Loop_sound {M S p1 mask0 : ℕ}
    (hMpos : 0 < M) (hS_gt : 42 < S) (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 97 ≤ p1) :
    ∀ {f k : ℕ},
      checkA1Loop M S p1 mask0 f (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ {a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}, k ≤ a1 →
        p2.Prime → Odd p2 → p1 + 2 ≤ p2 → 1 ≤ a2 →
        p3.Prime → Odd p3 → p2 + 2 ≤ p3 → 1 ≤ a3 →
        p4.Prime → p3 + 2 ≤ p4 → 1 ≤ a4 →
        maskHas mask0 Δ →
        S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2) →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
          2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) →
        M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
          2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a1 p2 a2 p3 a3 p4 a4 Δ hka hp2 _ hp12 ha2 hp3 _ hp23 ha3 hp4 hp34 ha4 _ _ _ _ hnlt _
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
    have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
    have hp4_ge : p1 + 6 ≤ p4 ^ a4 := le_trans (by omega : p1 + 6 ≤ p4) (base_le_pow hp4.pos ha4)
    have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤
        M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge) hp4_ge
    omega
  | succ f ih =>
    intro k hchk a1 p2 a2 p3 a3 p4 a4 Δ hka hp2 hp2_odd hp12 ha2 hp3 hp3_odd hp23 ha3 hp4 hp34 ha4
      hmask0 hS1def hS2def hS3def hnlt hσ
    simp only [checkA1Loop] at hchk
    by_cases hlim : LIMIT ≤ M * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6)
    · have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
      have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
      have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
      have hp4_ge : p1 + 6 ≤ p4 ^ a4 := le_trans (by omega : p1 + 6 ≤ p4) (base_le_pow hp4.pos ha4)
      have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤
          M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge) hp4_ge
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
      have hS1_gt : 42 < S1 := lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right S (sigmaPE_pos p1 a1))
      have hM1_dvd : M1 ∣ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M1 _) _) _
      have hS1_dvd : S1 ∣ S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right S1 _) _) _
      have hgcd : Nat.gcd M1 S1 ∣ Δ := gcd_dvd_delta hM1_dvd hS1_dvd hσ
      have hmask1 : maskHas (filterMask mask0 (Nat.gcd M1 S1)) Δ := maskHas_filterMask hmask0 hgcd
      have hne0 : (filterMask mask0 (Nat.gcd M1 S1) == 0) = false :=
        beq_false_of_ne (maskHas_ne_zero hmask1)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hΔpos, _⟩ := maskHas_bounds hmask1
      have hD1pos : 0 < D1 := by omega
      have hab_n : 2 * (M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
          S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
      have hp2_cap : D1 * p2 < 6 * M1 :=
        p2_cap_of_abundant3 (by omega) hS1def hp2.one_lt (by omega) (by omega) hab_n
      have hp2_le_hi : p2 ≤ (6 * M1) / D1 :=
        (Nat.le_div_iff_mul_le hD1pos).mpr (by rw [mul_comm]; exact hp2_cap.le)
      rw [if_neg (by omega : ¬ (6 * M1) / D1 < p1 + 2)] at hok
      have hp1_odd_mod : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
      have hp2_odd_mod : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
      set idx := (p2 - (p1 + 2)) / 2
      have hp2_eq : p1 + 2 + 2 * idx = p2 := by omega
      have hidx_lt : idx < ((6 * M1) / D1 - (p1 + 2)) / 2 + 1 := by omega
      have hp2_lim : M1 * (p1 + 2 + 2 * idx) * (p1 + 2 + 2 * idx + 2) * (p1 + 2 + 2 * idx + 4) <
          LIMIT := by
        rw [hp2_eq]
        have h2 : p2 ≤ p2 ^ a2 := base_le_pow hp2.pos ha2
        have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
        have h4 : p2 + 4 ≤ p4 ^ a4 := le_trans (by omega : p2 + 4 ≤ p4) (base_le_pow hp4.pos ha4)
        calc M1 * p2 * (p2 + 2) * (p2 + 4) ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h2) h3) h4
          _ < LIMIT := hnlt
      have hbody := checkP2Tree_sound hok hidx_lt hp2_lim
      rw [hp2_eq] at hbody
      have hnot89 : notDiv89 p2 = true := notDiv89_of_prime_ge97 hp2 (by omega)
      simp only [checkP2Body, hnot89, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
      have hbody' : checkA2Loop M1 S1 p2 (filterMask mask0 (Nat.gcd M1 S1)) 5 (p2 ^ 1) (sigmaPE p2 1) = true := by
        simpa [pow_one, sigmaPE_one] using hbody
      exact checkA2Loop_sound hM1pos hS1_gt hp2 (by omega) hbody' ha2 hp3 hp3_odd hp23 ha3 hp4 hp34
        ha4 hmask1 hS2def hS3def hnlt hσ
    · have hstep_pe : p1 ^ k * p1 = p1 ^ (k + 1) := (pow_succ p1 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a1) hp2 hp2_odd hp12 ha2 hp3 hp3_odd hp23 ha3 hp4 hp34 ha4
        hmask0 hS1def hS2def hS3def hnlt hσ

private def checkP1Body (M S mask0 p1 : ℕ) : Bool :=
  if !notDiv89 p1 then true
  else checkA1Loop M S p1 mask0 5 p1 (p1 + 1)

private def checkP1Linear (M S mask0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, p1 =>
    if LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else checkP1Body M S mask0 p1 && checkP1Linear M S mask0 f (p1 + 2)

private lemma checkP1Linear_sound {M S mask0 : ℕ} :
    ∀ {f p10 k : ℕ},
      checkP1Linear M S mask0 f p10 = true →
      k < f →
      M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) * (p10 + 2 * k + 6) < LIMIT →
      checkP1Body M S mask0 (p10 + 2 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ hk _; omega
  | succ f ih =>
    intro p10 k hchk hk hlt
    simp only [checkP1Linear] at hchk
    by_cases hlim : LIMIT ≤ M * p10 * (p10 + 2) * (p10 + 4) * (p10 + 6)
    · have hle : M * p10 * (p10 + 2) * (p10 + 4) * (p10 + 6) ≤
          M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) * (p10 + 2 * k + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega))
          (by omega)) (by omega)) (by omega)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p10 + 2 + 2 * k' = p10 + 2 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp] at hih

private def checkP1Tree (M S mask0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, len, p1 => checkP1Linear M S mask0 len p1
  | depth + 1, len, p1 =>
    if LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else if len ≤ 64 then checkP1Linear M S mask0 len p1
    else
      let half := len / 2
      checkP1Tree M S mask0 depth half p1 &&
        checkP1Tree M S mask0 depth (len - half) (p1 + 2 * half)

private lemma checkP1Tree_sound {M S mask0 : ℕ} :
    ∀ {depth len p10 k : ℕ},
      checkP1Tree M S mask0 depth len p10 = true →
      k < len →
      M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) * (p10 + 2 * k + 6) < LIMIT →
      checkP1Body M S mask0 (p10 + 2 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p10 k hchk hk hlt
    exact checkP1Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p10 k hchk hk hlt
    simp only [checkP1Tree] at hchk
    by_cases hlim : LIMIT ≤ M * p10 * (p10 + 2) * (p10 + 4) * (p10 + 6)
    · have hle : M * p10 * (p10 + 2) * (p10 + 4) * (p10 + 6) ≤
          M * (p10 + 2 * k) * (p10 + 2 * k + 2) * (p10 + 2 * k + 4) * (p10 + 2 * k + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (by omega))
          (by omega)) (by omega)) (by omega)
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
  else
    let mask0 := filterMask 31 (Nat.gcd M S)
    if mask0 == 0 then true
    else
      let D := 2 * M - S
      let p1Hi := (8 * M) / D
      if p1Hi < 97 then true
      else
        let len := (p1Hi - 97) / 2 + 1
        checkP1Tree M S mask0 8 len 97

private lemma checkPrefixBody_sound {M S p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (hMpos : 0 < M) (hS_gt : 42 < S) (hMdef : S < 2 * M)
    (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_ge : 97 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hp4 : p4.Prime) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hΔ5 : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (hS1def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hS2def : S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hS3def : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hnlt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hσ : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hchk : checkPrefixBody M S = true) : False := by
  have hM_dvd : M ∣ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _
  have hS_dvd : S ∣ S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right S _) _) _) _
  have hgcd : Nat.gcd M S ∣ Δ := gcd_dvd_delta hM_dvd hS_dvd hσ
  have hmask0 : maskHas (filterMask 31 (Nat.gcd M S)) Δ :=
    maskHas_filterMask (maskHas_31 hΔ5) hgcd
  have hne0 : (filterMask 31 (Nat.gcd M S) == 0) = false :=
    beq_false_of_ne (maskHas_ne_zero hmask0)
  simp only [checkPrefixBody, if_neg (by omega : ¬ 2 * M ≤ S),
    hne0, Bool.false_eq_true, ↓reduceIte] at hchk
  set D := 2 * M - S
  have hDpos : 0 < D := by omega
  have ⟨hΔpos, _⟩ := maskHas_bounds hmask0
  have hab_n : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
  have hp1_cap : D * p1 < 8 * M :=
    p1_cap_of_abundant4 (by omega) hMdef hp1.one_lt (by omega) (by omega) (by omega) hab_n
  have hp1_le_hi : p1 ≤ (8 * M) / D :=
    (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hp1_cap.le)
  rw [if_neg (by omega : ¬ (8 * M) / D < 97)] at hchk
  have hp1_odd_mod : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
  set idx := (p1 - 97) / 2
  have hp1_eq : 97 + 2 * idx = p1 := by omega
  have hidx_lt : idx < ((8 * M) / D - 97) / 2 + 1 := by omega
  have hp1_lim : M * (97 + 2 * idx) * (97 + 2 * idx + 2) * (97 + 2 * idx + 4) *
      (97 + 2 * idx + 6) < LIMIT := by
    rw [hp1_eq]
    have h1 : p1 ≤ p1 ^ a1 := base_le_pow hp1.pos ha1
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega : p1 + 4 ≤ p3) (base_le_pow hp3.pos ha3)
    have h4 : p1 + 6 ≤ p4 ^ a4 := le_trans (by omega : p1 + 6 ≤ p4) (base_le_pow hp4.pos ha4)
    calc M * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3) h4
      _ < LIMIT := hnlt
  have hbody := checkP1Tree_sound hchk hidx_lt hp1_lim
  rw [hp1_eq] at hbody
  have hnot89 : notDiv89 p1 = true := notDiv89_of_prime_ge97 hp1 hp1_ge
  simp only [checkP1Body, hnot89, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hbody' : checkA1Loop M S p1 (filterMask 31 (Nat.gcd M S)) 5 (p1 ^ 1) (sigmaPE p1 1) = true := by
    simpa [pow_one, sigmaPE_one] using hbody
  exact checkA1Loop_sound hMpos hS_gt hp1 hp1_odd hp1_ge hbody' ha1 hp2 hp2_odd hp12 ha2 hp3 hp3_odd
    hp23 ha3 hp4 hp34 ha4 hmask0 hS1def hS2def hS3def hnlt hσ

private def TAIL_MIN : ℕ := 97 * 101 * 103 * 107

private def checkE59Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * TAIL_MIN)
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * TAIL_MIN then true
    else checkPrefixBody M (S0 * se) && checkE59Loop M0 S0 f (pe * 59) (se * 59 + 1)

private def checkE31Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * 59 * TAIL_MIN)
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * 59 * TAIL_MIN then true
    else checkE59Loop M (S0 * se) 5 59 60 && checkE31Loop M0 S0 f (pe * 31) (se * 31 + 1)

private def checkE29Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * 31 * 59 * TAIL_MIN)
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * 31 * 59 * TAIL_MIN then true
    else checkE31Loop M (S0 * se) 5 31 32 && checkE29Loop M0 S0 f (pe * 29) (se * 29 + 1)

private def checkE19Loop (M0 S0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * 29 * 31 * 59 * TAIL_MIN)
  | f + 1, pe, se =>
    let M := M0 * pe
    if LIMIT ≤ M * 29 * 31 * 59 * TAIL_MIN then true
    else checkE29Loop M (S0 * se) 5 29 30 && checkE19Loop M0 S0 f (pe * 19) (se * 19 + 1)

private def checkE3Loop : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ pe * 7 * 19 * 29 * 31 * 59 * TAIL_MIN)
  | f + 1, pe, se =>
    let M := pe * 7
    if LIMIT ≤ M * 19 * 29 * 31 * 59 * TAIL_MIN then true
    else checkE19Loop M (se * 8) 6 19 20 && checkE3Loop f (pe * 3) (se * 3 + 1)

private lemma checkE59Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE59Loop M0 S0 f (59 ^ k) (sigmaPE 59 k) = true →
      ∀ {e59 : ℕ}, k ≤ e59 → M0 * 59 ^ e59 * TAIL_MIN < LIMIT →
        checkPrefixBody (M0 * 59 ^ e59) (S0 * sigmaPE 59 e59) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e59 hke hsz
    simp only [checkE59Loop, decide_eq_true_eq] at hchk
    have hpow : 59 ^ k ≤ 59 ^ e59 := Nat.pow_le_pow_right (by norm_num) hke
    have hle : M0 * 59 ^ k * TAIL_MIN ≤ M0 * 59 ^ e59 * TAIL_MIN :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hpow)
    omega
  | succ f ih =>
    intro k hchk e59 hke hsz
    simp only [checkE59Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 59 ^ k * TAIL_MIN
    · have hpow : 59 ^ k ≤ 59 ^ e59 := Nat.pow_le_pow_right (by norm_num) hke
      have hle : M0 * 59 ^ k * TAIL_MIN ≤ M0 * 59 ^ e59 * TAIL_MIN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hpow)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e59 = k
    · subst heq; exact hchk.1
    · have hpe : 59 ^ k * 59 = 59 ^ (k + 1) := (pow_succ 59 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) hsz

private lemma checkE31Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE31Loop M0 S0 f (31 ^ k) (sigmaPE 31 k) = true →
      ∀ {e31 e59 : ℕ}, k ≤ e31 → 1 ≤ e59 → M0 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN < LIMIT →
        checkPrefixBody (M0 * 31 ^ e31 * 59 ^ e59) (S0 * sigmaPE 31 e31 * sigmaPE 59 e59) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e31 e59 hke he59 hsz
    simp only [checkE31Loop, decide_eq_true_eq] at hchk
    have h1 : 31 ^ k ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) hke
    have h2 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
    have hle : M0 * 31 ^ k * 59 * TAIL_MIN ≤ M0 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2)
    omega
  | succ f ih =>
    intro k hchk e31 e59 hke he59 hsz
    simp only [checkE31Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 31 ^ k * 59 * TAIL_MIN
    · have h1 : 31 ^ k ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) hke
      have h2 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
      have hle : M0 * 31 ^ k * 59 * TAIL_MIN ≤ M0 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e31 = k
    · subst heq
      have h59_1 : (59 : ℕ) = 59 ^ 1 := (pow_one 59).symm
      have h60_1 : (60 : ℕ) = sigmaPE 59 1 := by decide
      have h1 := hchk.1
      rw [h60_1, h59_1] at h1
      exact checkE59Loop_sound h1 he59 hsz
    · have hpe : 31 ^ k * 31 = 31 ^ (k + 1) := (pow_succ 31 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he59 hsz

private lemma checkE29Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE29Loop M0 S0 f (29 ^ k) (sigmaPE 29 k) = true →
      ∀ {e29 e31 e59 : ℕ}, k ≤ e29 → 1 ≤ e31 → 1 ≤ e59 →
        M0 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN < LIMIT →
        checkPrefixBody (M0 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59)
          (S0 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e29 e31 e59 hke he31 he59 hsz
    simp only [checkE29Loop, decide_eq_true_eq] at hchk
    have h1 : 29 ^ k ≤ 29 ^ e29 := Nat.pow_le_pow_right (by norm_num) hke
    have h2 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
    have h3 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
    have hle : M0 * 29 ^ k * 31 * 59 * TAIL_MIN ≤
        M0 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3)
    omega
  | succ f ih =>
    intro k hchk e29 e31 e59 hke he31 he59 hsz
    simp only [checkE29Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 29 ^ k * 31 * 59 * TAIL_MIN
    · have h1 : 29 ^ k ≤ 29 ^ e29 := Nat.pow_le_pow_right (by norm_num) hke
      have h2 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
      have h3 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
      have hle : M0 * 29 ^ k * 31 * 59 * TAIL_MIN ≤
          M0 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e29 = k
    · subst heq
      have h31_1 : (31 : ℕ) = 31 ^ 1 := (pow_one 31).symm
      have h32_1 : (32 : ℕ) = sigmaPE 31 1 := by decide
      have h1 := hchk.1
      rw [h32_1, h31_1] at h1
      exact checkE31Loop_sound h1 he31 he59 hsz
    · have hpe : 29 ^ k * 29 = 29 ^ (k + 1) := (pow_succ 29 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he31 he59 hsz

private lemma checkE19Loop_sound {M0 S0 : ℕ} :
    ∀ {f k : ℕ},
      checkE19Loop M0 S0 f (19 ^ k) (sigmaPE 19 k) = true →
      ∀ {e19 e29 e31 e59 : ℕ}, k ≤ e19 → 1 ≤ e29 → 1 ≤ e31 → 1 ≤ e59 →
        M0 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN < LIMIT →
        checkPrefixBody (M0 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59)
          (S0 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e19 e29 e31 e59 hke he29 he31 he59 hsz
    simp only [checkE19Loop, decide_eq_true_eq] at hchk
    have h1 : 19 ^ k ≤ 19 ^ e19 := Nat.pow_le_pow_right (by norm_num) hke
    have h2 : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
    have h3 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
    have h4 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
    have hle : M0 * 19 ^ k * 29 * 31 * 59 * TAIL_MIN ≤
        M0 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3) h4)
    omega
  | succ f ih =>
    intro k hchk e19 e29 e31 e59 hke he29 he31 he59 hsz
    simp only [checkE19Loop] at hchk
    by_cases hlim : LIMIT ≤ M0 * 19 ^ k * 29 * 31 * 59 * TAIL_MIN
    · have h1 : 19 ^ k ≤ 19 ^ e19 := Nat.pow_le_pow_right (by norm_num) hke
      have h2 : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
      have h3 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
      have h4 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
      have hle : M0 * 19 ^ k * 29 * 31 * 59 * TAIL_MIN ≤
          M0 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3) h4)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e19 = k
    · subst heq
      have h29_1 : (29 : ℕ) = 29 ^ 1 := (pow_one 29).symm
      have h30_1 : (30 : ℕ) = sigmaPE 29 1 := by decide
      have h1 := hchk.1
      rw [h30_1, h29_1] at h1
      exact checkE29Loop_sound h1 he29 he31 he59 hsz
    · have hpe : 19 ^ k * 19 = 19 ^ (k + 1) := (pow_succ 19 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he29 he31 he59 hsz

private lemma checkE3Loop_sound :
    ∀ {f k : ℕ},
      checkE3Loop f (3 ^ k) (sigmaPE 3 k) = true →
      ∀ {e3 e19 e29 e31 e59 : ℕ}, k ≤ e3 → 1 ≤ e19 → 1 ≤ e29 → 1 ≤ e31 → 1 ≤ e59 →
        3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN < LIMIT →
        checkPrefixBody (3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59)
          (sigmaPE 3 e3 * 8 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e3 e19 e29 e31 e59 hke he19 he29 he31 he59 hsz
    simp only [checkE3Loop, decide_eq_true_eq] at hchk
    have h0 : 3 ^ k ≤ 3 ^ e3 := Nat.pow_le_pow_right (by norm_num) hke
    have h1 : 19 ≤ 19 ^ e19 := base_le_pow (by norm_num) he19
    have h2 : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
    have h3 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
    have h4 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
    have hle : 3 ^ k * 7 * 19 * 29 * 31 * 59 * TAIL_MIN ≤
        3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h0) h1) h2) h3) h4)
    omega
  | succ f ih =>
    intro k hchk e3 e19 e29 e31 e59 hke he19 he29 he31 he59 hsz
    simp only [checkE3Loop] at hchk
    by_cases hlim : LIMIT ≤ 3 ^ k * 7 * 19 * 29 * 31 * 59 * TAIL_MIN
    · have h0 : 3 ^ k ≤ 3 ^ e3 := Nat.pow_le_pow_right (by norm_num) hke
      have h1 : 19 ≤ 19 ^ e19 := base_le_pow (by norm_num) he19
      have h2 : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
      have h3 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
      have h4 : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
      have hle : 3 ^ k * 7 * 19 * 29 * 31 * 59 * TAIL_MIN ≤
          3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h0) h1) h2) h3) h4)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e3 = k
    · subst heq
      have h19_1 : (19 : ℕ) = 19 ^ 1 := (pow_one 19).symm
      have h20_1 : (20 : ℕ) = sigmaPE 19 1 := by decide
      have h1 := hchk.1
      rw [h20_1, h19_1] at h1
      exact checkE19Loop_sound h1 he19 he29 he31 he59 hsz
    · have hpe : 3 ^ k * 3 = 3 ^ (k + 1) := (pow_succ 3 k).symm
      rw [hpe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega) he19 he29 he31 he59 hsz

/- Eight balanced `decide +kernel` shards covering all `(e3 ≥ 4, e19 ≥ 1, e29 ≥ 1, e31 ≥ 1, e59 ≥ 1)` -/

private theorem shard_e3_4_e19_1_e29_1 :
    checkE31Loop (81 * 7 * 19 * 29) (121 * 8 * 20 * 30) 5 31 32 = true := by
  decide +kernel

private theorem shard_e3_4_e19_1_e29_ge2 :
    checkE29Loop (81 * 7 * 19) (121 * 8 * 20) 4 (29 ^ 2) (sigmaPE 29 2) = true := by
  decide +kernel

private theorem shard_e3_4_e19_ge2 :
    checkE19Loop (81 * 7) (121 * 8) 5 (19 ^ 2) (sigmaPE 19 2) = true := by
  decide +kernel

private theorem shard_e3_5 :
    checkE19Loop (243 * 7) (364 * 8) 6 19 20 = true := by
  decide +kernel

private theorem shard_e3_6_e19_1_e29_1 :
    checkE31Loop (729 * 7 * 19 * 29) (1093 * 8 * 20 * 30) 5 31 32 = true := by
  decide +kernel

private theorem shard_e3_6_e19_1_e29_ge2 :
    checkE29Loop (729 * 7 * 19) (1093 * 8 * 20) 4 (29 ^ 2) (sigmaPE 29 2) = true := by
  decide +kernel

private theorem shard_e3_6_e19_ge2 :
    checkE19Loop (729 * 7) (1093 * 8) 5 (19 ^ 2) (sigmaPE 19 2) = true := by
  decide +kernel

private theorem shard_e3_ge7 :
    checkE3Loop 8 (3 ^ 7) (sigmaPE 3 7) = true := by
  decide +kernel

private lemma checkAllE3_sound {e3 e19 e29 e31 e59 : ℕ}
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he29 : 1 ≤ e29) (he31 : 1 ≤ e31) (he59 : 1 ≤ e59)
    (hsz : 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 * TAIL_MIN < LIMIT) :
    checkPrefixBody (3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59)
      (sigmaPE 3 e3 * 8 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59) = true := by
  by_cases h3_4 : e3 = 4
  · subst h3_4
    have hp3 : (3 : ℕ) ^ 4 = 81 := by norm_num
    have hs3 : sigmaPE 3 4 = 121 := by decide
    rw [hp3, hs3]; rw [hp3] at hsz
    by_cases h19_1 : e19 = 1
    · subst h19_1
      have hp19 : (19 : ℕ) ^ 1 = 19 := by norm_num
      have hs19 : sigmaPE 19 1 = 20 := by decide
      rw [hp19, hs19]; rw [hp19] at hsz
      by_cases h29_1 : e29 = 1
      · subst h29_1
        have hp29 : (29 : ℕ) ^ 1 = 29 := by norm_num
        have hs29 : sigmaPE 29 1 = 30 := by decide
        rw [hp29, hs29]; rw [hp29] at hsz
        have h31_1 : (31 : ℕ) = 31 ^ 1 := (pow_one 31).symm
        have h32_1 : (32 : ℕ) = sigmaPE 31 1 := by decide
        have h1 := shard_e3_4_e19_1_e29_1
        rw [h32_1, h31_1] at h1
        exact checkE31Loop_sound h1 he31 he59 hsz
      · exact checkE29Loop_sound shard_e3_4_e19_1_e29_ge2 (by omega : 2 ≤ e29) he31 he59 hsz
    · exact checkE19Loop_sound shard_e3_4_e19_ge2 (by omega : 2 ≤ e19) he29 he31 he59 hsz
  · by_cases h3_5 : e3 = 5
    · subst h3_5
      have hp3 : (3 : ℕ) ^ 5 = 243 := by norm_num
      have hs3 : sigmaPE 3 5 = 364 := by decide
      rw [hp3, hs3]; rw [hp3] at hsz
      have h19_1 : (19 : ℕ) = 19 ^ 1 := (pow_one 19).symm
      have h20_1 : (20 : ℕ) = sigmaPE 19 1 := by decide
      have h1 := shard_e3_5
      rw [h20_1, h19_1] at h1
      exact checkE19Loop_sound h1 he19 he29 he31 he59 hsz
    · by_cases h3_6 : e3 = 6
      · subst h3_6
        have hp3 : (3 : ℕ) ^ 6 = 729 := by norm_num
        have hs3 : sigmaPE 3 6 = 1093 := by decide
        rw [hp3, hs3]; rw [hp3] at hsz
        by_cases h19_1 : e19 = 1
        · subst h19_1
          have hp19 : (19 : ℕ) ^ 1 = 19 := by norm_num
          have hs19 : sigmaPE 19 1 = 20 := by decide
          rw [hp19, hs19]; rw [hp19] at hsz
          by_cases h29_1 : e29 = 1
          · subst h29_1
            have hp29 : (29 : ℕ) ^ 1 = 29 := by norm_num
            have hs29 : sigmaPE 29 1 = 30 := by decide
            rw [hp29, hs29]; rw [hp29] at hsz
            have h31_1 : (31 : ℕ) = 31 ^ 1 := (pow_one 31).symm
            have h32_1 : (32 : ℕ) = sigmaPE 31 1 := by decide
            have h1 := shard_e3_6_e19_1_e29_1
            rw [h32_1, h31_1] at h1
            exact checkE31Loop_sound h1 he31 he59 hsz
          · exact checkE29Loop_sound shard_e3_6_e19_1_e29_ge2 (by omega : 2 ≤ e29) he31 he59 hsz
        · exact checkE19Loop_sound shard_e3_6_e19_ge2 (by omega : 2 ≤ e19) he29 he31 he59 hsz
      · exact checkE3Loop_sound shard_e3_ge7 (by omega : 7 ≤ e3) he19 he29 he31 he59 hsz

/- ### Part 5: Extracted 9-step `GoodCov` helper and main theorem `h3_main` -/

private lemma goodCov_n_of_params {e3 e19 e29 e31 e59 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he29 : 1 ≤ e29) (he31 : 1 ≤ e31) (he59 : 1 ≤ e59)
    (hp1_prime : p1.Prime) (hp1_ge97 : 97 ≤ p1) (hp1_le : p1 ≤ 1150) (ha1 : 1 ≤ a1)
    (hp2_prime : p2.Prime) (hp12 : p1 + 2 ≤ p2) (hp2_ge101 : 101 ≤ p2) (hp2_le : p2 ≤ 2622) (ha2 : 1 ≤ a2)
    (hp3_prime : p3.Prime) (hp23 : p2 + 2 ≤ p3) (hp3_ge103 : 103 ≤ p3) (hp3_le : p3 ≤ 13365) (ha3 : 1 ≤ a3)
    (hp4_prime : p4.Prime) (hp34 : p3 + 2 ≤ p4) (hp4_le : p4 ≤ 1734288) :
    let M := 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59
    let n := M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    ∃ U9, GoodCov n.divisors U9 ∧ 10773 * U9 = 8541 * n := by
  dsimp only
  set M := 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59
  set n := M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hM_pos : 0 < M := by positivity
  have h29_ge : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
  have h31_ge : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
  have h59_ge : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have hcop_pref : ∀ {q : ℕ}, q.Prime → 97 ≤ q → Nat.Coprime M q := by
    intro q hq hq97
    have h1 : Nat.Coprime 3 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h2 : Nat.Coprime 7 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h3 : Nat.Coprime 19 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h4 : Nat.Coprime 29 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h5 : Nat.Coprime 31 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h6 : Nat.Coprime 59 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    dsimp [M]
    exact (((((h1.pow_left e3).mul_left h2).mul_left (h3.pow_left e19)).mul_left
      (h4.pow_left e29)).mul_left (h5.pow_left e31)).mul_left (h6.pow_left e59)
  have hcov1 : GoodCov (10773 * 3 ^ (e3 - 4)).divisors (8541 * 3 ^ (e3 - 4)) :=
    goodCov_mul_res_pow (by norm_num) (by decide) (by norm_num : (133 : ℕ) ∣ 10773)
      (by decide : ¬ (3 : ℕ) ∣ 133) res3_cover base10773_goodCov (by norm_num) (e3 - 4)
  have hm1_eq : 10773 * 3 ^ (e3 - 4) = 3 ^ e3 * 7 * 19 := by
    have h3p : 81 * 3 ^ (e3 - 4) = 3 ^ e3 := by
      conv_rhs => rw [show e3 = (e3 - 4) + 4 by omega, pow_add]
      ring
    calc 10773 * 3 ^ (e3 - 4) = (81 * 3 ^ (e3 - 4)) * 7 * 19 := by ring
      _ = 3 ^ e3 * 7 * 19 := by rw [h3p]
  rw [hm1_eq] at hcov1
  set U1 := 8541 * 3 ^ (e3 - 4)
  have hU1_ge : 8541 ≤ U1 := Nat.le_mul_of_pos_right 8541 (Nat.pow_pos (by norm_num))
  have h567_dvd : 567 ∣ 3 ^ e3 * 7 * 19 := by
    have h81d : 81 ∣ 3 ^ e3 := by
      have : (3 : ℕ) ^ 4 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 he3
      simpa using this
    rcases h81d with ⟨k, hk⟩
    exact ⟨k * 19, by rw [hk]; ring⟩
  have hcov2 : GoodCov (3 ^ e3 * 7 * 19 * 19 ^ (e19 - 1)).divisors (U1 * 19 ^ (e19 - 1)) :=
    goodCov_mul_res_pow (by positivity) (by decide) h567_dvd
      (by decide : ¬ (19 : ℕ) ∣ 567) res19_cover hcov1 (by omega) (e19 - 1)
  have hm2_eq : 3 ^ e3 * 7 * 19 * 19 ^ (e19 - 1) = 3 ^ e3 * 7 * 19 ^ e19 := by
    have h19p : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ]
      ring
    calc 3 ^ e3 * 7 * 19 * 19 ^ (e19 - 1) = 3 ^ e3 * 7 * (19 * 19 ^ (e19 - 1)) := by ring
      _ = 3 ^ e3 * 7 * 19 ^ e19 := by rw [h19p]
  rw [hm2_eq] at hcov2
  set U2 := U1 * 19 ^ (e19 - 1)
  have hU2_ge : 8541 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by norm_num)))
  have hnd29 : ¬ (29 : ℕ) ∣ 3 ^ e3 * 7 * 19 ^ e19 :=
    not_dvd_of_coprime_prime (by decide)
      ((((by decide : Nat.Coprime 3 29).pow_left e3).mul_left (by decide : Nat.Coprime 7 29)).mul_left
        ((by decide : Nat.Coprime 19 29).pow_left e19))
  have hcov3 := goodCov_mul_prime_pow (by positivity) (by decide) hnd29 hcov2 (by omega) e29
  set U3 := U2 * 29 ^ e29
  have hU3_ge : 8541 * 29 ≤ U3 := Nat.mul_le_mul hU2_ge h29_ge
  have hnd31 : ¬ (31 : ℕ) ∣ 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 :=
    not_dvd_of_coprime_prime (by decide)
      (((((by decide : Nat.Coprime 3 31).pow_left e3).mul_left (by decide : Nat.Coprime 7 31)).mul_left
        ((by decide : Nat.Coprime 19 31).pow_left e19)).mul_left
        ((by decide : Nat.Coprime 29 31).pow_left e29))
  have hcov4 := goodCov_mul_prime_pow (by positivity) (by decide) hnd31 hcov3 (by omega) e31
  set U4 := U3 * 31 ^ e31
  have hU4_ge : 8541 * 29 * 31 ≤ U4 := Nat.mul_le_mul hU3_ge h31_ge
  have hnd59 : ¬ (59 : ℕ) ∣ 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 :=
    not_dvd_of_coprime_prime (by decide)
      ((((((by decide : Nat.Coprime 3 59).pow_left e3).mul_left (by decide : Nat.Coprime 7 59)).mul_left
        ((by decide : Nat.Coprime 19 59).pow_left e19)).mul_left
        ((by decide : Nat.Coprime 29 59).pow_left e29)).mul_left
        ((by decide : Nat.Coprime 31 59).pow_left e31))
  have hcov5 := goodCov_mul_prime_pow (by positivity) (by decide) hnd59 hcov4 (by omega) e59
  set U5 := U4 * 59 ^ e59
  have hU5_ge : 8541 * 29 * 31 * 59 ≤ U5 := Nat.mul_le_mul hU4_ge h59_ge
  have hnd_p1 : ¬ p1 ∣ M := not_dvd_of_coprime_prime hp1_prime (hcop_pref hp1_prime hp1_ge97)
  have hcov6 := goodCov_mul_prime_pow hM_pos hp1_prime hnd_p1 hcov5 (by omega) a1
  set U6 := U5 * p1 ^ a1
  have hU6_ge : 8541 * 29 * 31 * 59 * 97 ≤ U6 :=
    Nat.mul_le_mul hU5_ge (le_trans hp1_ge97 (base_le_pow hp1_prime.pos ha1))
  have hnd_p2 : ¬ p2 ∣ M * p1 ^ a1 :=
    not_dvd_of_coprime_prime hp2_prime
      ((hcop_pref hp2_prime (by omega)).mul_left
        (((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow_left a1))
  have hcov7 := goodCov_mul_prime_pow (by positivity) hp2_prime hnd_p2 hcov6 (by omega) a2
  set U7 := U6 * p2 ^ a2
  have hU7_ge : 8541 * 29 * 31 * 59 * 97 * 101 ≤ U7 :=
    Nat.mul_le_mul hU6_ge (le_trans hp2_ge101 (base_le_pow hp2_prime.pos ha2))
  have hnd_p3 : ¬ p3 ∣ M * p1 ^ a1 * p2 ^ a2 :=
    not_dvd_of_coprime_prime hp3_prime
      (((hcop_pref hp3_prime (by omega)).mul_left
        (((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow_left a1)).mul_left
        (((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow_left a2))
  have hcov8 := goodCov_mul_prime_pow (by positivity) hp3_prime hnd_p3 hcov7 (by omega) a3
  set U8 := U7 * p3 ^ a3
  have hU8_ge : 8541 * 29 * 31 * 59 * 97 * 101 * 103 ≤ U8 :=
    Nat.mul_le_mul hU7_ge (le_trans hp3_ge103 (base_le_pow hp3_prime.pos ha3))
  have hnd_p4 : ¬ p4 ∣ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    not_dvd_of_coprime_prime hp4_prime
      ((((hcop_pref hp4_prime (by omega)).mul_left
        (((coprime_of_prime_gt hp4_prime hp1_prime (by omega)).symm).pow_left a1)).mul_left
        (((coprime_of_prime_gt hp4_prime hp2_prime (by omega)).symm).pow_left a2)).mul_left
        (((coprime_of_prime_gt hp4_prime hp3_prime (by omega)).symm).pow_left a3))
  have hcov9 := goodCov_mul_prime_pow (by positivity) hp4_prime hnd_p4 hcov8 (by omega) a4
  set U9 := U8 * p4 ^ a4
  refine ⟨U9, hcov9, ?_⟩
  have h3p : 81 * 3 ^ (e3 - 4) = 3 ^ e3 := by
    conv_rhs => rw [show e3 = (e3 - 4) + 4 by omega, pow_add]
    ring
  have h19p : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
    conv_rhs => rw [show e19 = (e19 - 1) + 1 by omega, pow_succ]
    ring
  dsimp [U9, U8, U7, U6, U5, U4, U3, U2, U1, n, M]
  calc 10773 * (8541 * 3 ^ (e3 - 4) * 19 ^ (e19 - 1) * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
      = 8541 * ((81 * 3 ^ (e3 - 4)) * 7 * (19 * 19 ^ (e19 - 1)) * 29 ^ e29 * 31 ^ e31 *
          59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    _ = 8541 * (3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by rw [h3p, h19p]

private theorem h3_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3]
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ _ hn_lt hweird hdef
  -- Unpack xs = [(3, e3), (7, 1), (19, e19), (29, e29), (31, e31), (59, e59)]
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hslots
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hslots with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨q19, e19⟩, xs3⟩; · cases hslots with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨q29, e29⟩, xs4⟩; · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨⟨q31, e31⟩, xs5⟩; · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs5 with _ | ⟨⟨q59, e59⟩, xs6⟩; · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs6 with _ | ⟨_, _⟩; swap; · cases hslots with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases hslots with _ | ⟨h3, hslots⟩
  rcases hslots with _ | ⟨h7, hslots⟩
  rcases hslots with _ | ⟨h19, hslots⟩
  rcases hslots with _ | ⟨h29, hslots⟩
  rcases hslots with _ | ⟨h31, hslots⟩
  rcases hslots with _ | ⟨h59, hslots⟩
  cases hslots
  dsimp only at h3 h7 h19 h29 h31 h59
  rcases h3 with ⟨_, hq3, he3, _⟩; subst hq3
  rcases h7 with ⟨_, hq7, _, he7_fix⟩; subst hq7
  have he7 : e7 = 1 := (he7_fix rfl).symm
  subst he7
  rcases h19 with ⟨_, hq19, he19, _⟩; subst hq19
  rcases h29 with ⟨_, hq29, he29, _⟩; subst hq29
  rcases h31 with ⟨_, hq31, he31, _⟩; subst hq31
  rcases h59 with ⟨_, hq59, he59, _⟩; subst hq59
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨y4, ys4⟩; · simp at hys_len
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hys_len
  rcases y1 with ⟨p1, a1⟩
  rcases y2 with ⟨p2, a2⟩
  rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩
  dsimp only [List.foldr] at hys_fold
  rcases hys_fold with
    ⟨hp1_ge91, _, hp1_prime, hp1_odd, ha1,
     hp12, _, hp2_prime, hp2_odd, ha2,
     hp23, _, hp3_prime, hp3_odd, ha3,
     hp34, _, hp4_prime, hp4_odd, ha4, _⟩
  -- Composite cuts: 91, 93, 95, 99, 105 ⇒ 97 ≤ p1, 101 ≤ p2, 103 ≤ p3, 107 ≤ p4
  have hp1_ge97 : 97 ≤ p1 := by
    have h91 : ¬ Nat.Prime 91 := by decide
    have h92 : ¬ Nat.Prime 92 := by decide
    have h93 : ¬ Nat.Prime 93 := by decide
    have h94 : ¬ Nat.Prime 94 := by decide
    have h95 : ¬ Nat.Prime 95 := by decide
    have h96 : ¬ Nat.Prime 96 := by decide
    by_contra hlt
    have hcases : p1 = 91 ∨ p1 = 92 ∨ p1 = 93 ∨ p1 = 94 ∨ p1 = 95 ∨ p1 = 96 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hp2_ge101 : 101 ≤ p2 := by
    have h99 : ¬ Nat.Prime 99 := by decide
    have h100 : ¬ Nat.Prime 100 := by decide
    by_contra hlt
    have hcases : p2 = 99 ∨ p2 = 100 := by omega
    rcases hcases with rfl | rfl <;> contradiction
  have hp3_ge103 : 103 ≤ p3 := by omega
  have hp4_ge107 : 107 ≤ p4 := by
    have h105 : ¬ Nat.Prime 105 := by decide
    have h106 : ¬ Nat.Prime 106 := by decide
    by_contra hlt
    have hcases : p4 = 105 ∨ p4 = 106 := by omega
    rcases hcases with rfl | rfl <;> contradiction
  -- Rewrite n explicitly
  set M := 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59
  set n := M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hn_eq :
      (([(3, e3), (7, 1), (19, e19), (29, e29), (31, e31), (59, e59)] ++
          [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map
        (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = n := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    dsimp [n, M]; ring
  rw [hn_eq] at hn_lt hweird hdef
  change n < LIMIT at hn_lt
  have hM_pos : 0 < M := by positivity
  have hp1_pow_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le hp1_prime.one_lt (base_le_pow hp1_prime.pos ha1)
  have hp2_pow_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le hp2_prime.one_lt (base_le_pow hp2_prime.pos ha2)
  have hp3_pow_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le hp3_prime.one_lt (base_le_pow hp3_prime.pos ha3)
  have hp4_pow_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le hp4_prime.one_lt (base_le_pow hp4_prime.pos ha4)
  have hn_pos : 0 < n := by positivity
  have hdef_of_prop : ∀ d, d ∣ n → d < n → ∑ x ∈ d.divisors, x < 2 * d := by
    intro d hdvd hlt
    have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
    have hd_def := hdef d hmem
    rw [Nat.Deficient] at hd_def
    have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  -- Coprimality and multiplicativity of σ
  have hcop_pref : ∀ {q : ℕ}, q.Prime → 97 ≤ q → ∀ e, Nat.Coprime M (q ^ e) := by
    intro q hq hq97 e
    have h1 : Nat.Coprime 3 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h2 : Nat.Coprime 7 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h3 : Nat.Coprime 19 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h4 : Nat.Coprime 29 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h5 : Nat.Coprime 31 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h6 : Nat.Coprime 59 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    dsimp [M]
    exact (((((h1.pow _ _).mul_left (h2.pow_right e)).mul_left (h3.pow _ _)).mul_left
      (h4.pow _ _)).mul_left (h5.pow _ _)).mul_left (h6.pow _ _)
  have hcop_M_p1 : Nat.Coprime M (p1 ^ a1) := hcop_pref hp1_prime hp1_ge97 a1
  have hcop_M_p2 : Nat.Coprime M (p2 ^ a2) := hcop_pref hp2_prime (by omega) a2
  have hcop_M_p3 : Nat.Coprime M (p3 ^ a3) := hcop_pref hp3_prime (by omega) a3
  have hcop_M_p4 : Nat.Coprime M (p4 ^ a4) := hcop_pref hp4_prime (by omega) a4
  have hcop_p1_p2 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow _ _
  have hcop_p1_p3 : Nat.Coprime (p1 ^ a1) (p3 ^ a3) :=
    ((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow _ _
  have hcop_p1_p4 : Nat.Coprime (p1 ^ a1) (p4 ^ a4) :=
    ((coprime_of_prime_gt hp4_prime hp1_prime (by omega)).symm).pow _ _
  have hcop_p2_p3 : Nat.Coprime (p2 ^ a2) (p3 ^ a3) :=
    ((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow _ _
  have hcop_p2_p4 : Nat.Coprime (p2 ^ a2) (p4 ^ a4) :=
    ((coprime_of_prime_gt hp4_prime hp2_prime (by omega)).symm).pow _ _
  have hcop_p3_p4 : Nat.Coprime (p3 ^ a3) (p4 ^ a4) :=
    ((coprime_of_prime_gt hp4_prime hp3_prime (by omega)).symm).pow _ _
  have hcop_M1_p2 : Nat.Coprime (M * p1 ^ a1) (p2 ^ a2) := hcop_M_p2.mul_left hcop_p1_p2
  have hcop_M2_p3 : Nat.Coprime (M * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (hcop_M_p3.mul_left hcop_p1_p3).mul_left hcop_p2_p3
  have hcop_M3_p4 : Nat.Coprime (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4) :=
    ((hcop_M_p4.mul_left hcop_p1_p4).mul_left hcop_p2_p4).mul_left hcop_p3_p4
  set S := sigmaPE 3 e3 * 8 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59
  have hS_eq : ∑ d ∈ M.divisors, d = S := by
    have hc1 : Nat.Coprime (3 ^ e3) 7 := (by decide : Nat.Coprime 3 7).pow_left e3
    have hc2 : Nat.Coprime (3 ^ e3 * 7) (19 ^ e19) :=
      ((by decide : Nat.Coprime 3 19).pow _ _).mul_left ((by decide : Nat.Coprime 7 19).pow_right e19)
    have hc3 : Nat.Coprime (3 ^ e3 * 7 * 19 ^ e19) (29 ^ e29) :=
      (((by decide : Nat.Coprime 3 29).pow _ _).mul_left ((by decide : Nat.Coprime 7 29).pow_right e29)).mul_left
        ((by decide : Nat.Coprime 19 29).pow _ _)
    have hc4 : Nat.Coprime (3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29) (31 ^ e31) :=
      ((((by decide : Nat.Coprime 3 31).pow _ _).mul_left ((by decide : Nat.Coprime 7 31).pow_right e31)).mul_left
        ((by decide : Nat.Coprime 19 31).pow _ _)).mul_left ((by decide : Nat.Coprime 29 31).pow _ _)
    have hc5 : Nat.Coprime (3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31) (59 ^ e59) :=
      (((((by decide : Nat.Coprime 3 59).pow _ _).mul_left ((by decide : Nat.Coprime 7 59).pow_right e59)).mul_left
        ((by decide : Nat.Coprime 19 59).pow _ _)).mul_left ((by decide : Nat.Coprime 29 59).pow _ _)).mul_left
        ((by decide : Nat.Coprime 31 59).pow _ _)
    have hM3 : M = 3 ^ e3 * 7 * 19 ^ e19 * 29 ^ e29 * 31 ^ e31 * 59 ^ e59 := rfl
    have h7s : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide
    rw [hM3, sum_divisors_mul_coprime hc5, sum_divisors_mul_coprime hc4,
      sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3), h7s,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 19),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 29),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 31),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 59)]
  have hσ_n :
      ∑ d ∈ n.divisors, d = S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [show n = M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 from rfl,
      sum_divisors_mul_coprime hcop_M3_p4, sum_divisors_mul_coprime hcop_M2_p3,
      sum_divisors_mul_coprime hcop_M1_p2, sum_divisors_mul_coprime hcop_M_p1, hS_eq,
      sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp2_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp3_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp4_prime]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hab := hweird.1
    rw [Nat.Abundant] at hab
    have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  -- Size bounds on M, p1, p2, p3, p4
  have h3_ge81 : 81 ≤ 3 ^ e3 := by
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by norm_num) he3
  have h19_ge : 19 ≤ 19 ^ e19 := base_le_pow (by norm_num) he19
  have h29_ge : 29 ≤ 29 ^ e29 := base_le_pow (by norm_num) he29
  have h31_ge : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
  have h59_ge : 59 ≤ 59 ^ e59 := base_le_pow (by norm_num) he59
  have hM_ge_base : 571410693 ≤ M := by
    have h1 : 81 * 7 * 19 * 29 * 31 * 59 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 7 h3_ge81) h19_ge) h29_ge) h31_ge) h59_ge
    omega
  have hp1_le_sz : p1 ≤ 1150 := by
    have h1 : 571410693 * p1 * p1 * p1 * p1 < LIMIT := by
      have h1a : p1 ≤ p1 ^ a1 := base_le_pow hp1_prime.pos ha1
      have h2a : p1 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow hp2_prime.pos ha2)
      have h3a : p1 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3_prime.pos ha3)
      have h4a : p1 ≤ p4 ^ a4 := le_trans (by omega) (base_le_pow hp4_prime.pos ha4)
      calc 571410693 * p1 * p1 * p1 * p1 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a) h4a
        _ < LIMIT := hn_lt
    by_contra hgt
    have hge : 1151 ≤ p1 := by omega
    have hq : 571410693 * 1151 * 1151 * 1151 * 1151 ≤ 571410693 * p1 * p1 * p1 * p1 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge) hge) hge
    have hbad : LIMIT ≤ 571410693 * 1151 * 1151 * 1151 * 1151 := by norm_num [LIMIT]
    omega
  have hp2_le_sz : p2 ≤ 2622 := by
    have h1 : 571410693 * 97 * p2 * p2 * p2 < LIMIT := by
      have h1a : 97 ≤ p1 ^ a1 := le_trans hp1_ge97 (base_le_pow hp1_prime.pos ha1)
      have h2a : p2 ≤ p2 ^ a2 := base_le_pow hp2_prime.pos ha2
      have h3a : p2 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3_prime.pos ha3)
      have h4a : p2 ≤ p4 ^ a4 := le_trans (by omega) (base_le_pow hp4_prime.pos ha4)
      calc 571410693 * 97 * p2 * p2 * p2 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a) h4a
        _ < LIMIT := hn_lt
    by_contra hgt
    have hge : 2623 ≤ p2 := by omega
    have hc : 571410693 * 97 * 2623 * 2623 * 2623 ≤ 571410693 * 97 * p2 * p2 * p2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge) hge
    have hbad : LIMIT ≤ 571410693 * 97 * 2623 * 2623 * 2623 := by norm_num [LIMIT]
    omega
  have hp3_le_sz : p3 ≤ 13365 := by
    have h1 : 571410693 * 97 * 101 * p3 * p3 < LIMIT := by
      have h1a : 97 ≤ p1 ^ a1 := le_trans hp1_ge97 (base_le_pow hp1_prime.pos ha1)
      have h2a : 101 ≤ p2 ^ a2 := le_trans hp2_ge101 (base_le_pow hp2_prime.pos ha2)
      have h3a : p3 ≤ p3 ^ a3 := base_le_pow hp3_prime.pos ha3
      have h4a : p3 ≤ p4 ^ a4 := le_trans (by omega) (base_le_pow hp4_prime.pos ha4)
      calc 571410693 * 97 * 101 * p3 * p3 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a) h4a
        _ < LIMIT := hn_lt
    by_contra hgt
    have hge : 13366 ≤ p3 := by omega
    have hs : 571410693 * 97 * 101 * 13366 * 13366 ≤ 571410693 * 97 * 101 * p3 * p3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge
    have hbad : LIMIT ≤ 571410693 * 97 * 101 * 13366 * 13366 := by norm_num [LIMIT]
    omega
  have hp4_le_sz : p4 ≤ 1734288 := by
    have h1 : 571410693 * 97 * 101 * 103 * p4 < LIMIT := by
      have h1a : 97 ≤ p1 ^ a1 := le_trans hp1_ge97 (base_le_pow hp1_prime.pos ha1)
      have h2a : 101 ≤ p2 ^ a2 := le_trans hp2_ge101 (base_le_pow hp2_prime.pos ha2)
      have h3a : 103 ≤ p3 ^ a3 := le_trans hp3_ge103 (base_le_pow hp3_prime.pos ha3)
      have h4a : p4 ≤ p4 ^ a4 := base_le_pow hp4_prime.pos ha4
      calc 571410693 * 97 * 101 * 103 * p4 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base h1a) h2a) h3a) h4a
        _ < LIMIT := hn_lt
    norm_num [LIMIT] at h1; omega
  -- Step 2: 9-step GoodCov lift from 10773 = 81 * 7 * 19 to n
  obtain ⟨U9, hcov9, hU9_eq⟩ := goodCov_n_of_params he3 he19 he29 he31 he59
    hp1_prime hp1_ge97 hp1_le_sz ha1 hp2_prime hp12 hp2_ge101 hp2_le_sz ha2
    hp3_prime hp23 hp3_ge103 hp3_le_sz ha3 hp4_prime hp34 hp4_le_sz (a4 := a4)
  -- Proper-divisor deficiencies and Δ ∈ {2, 6, 14, 18, 42}
  have hM_def : S < 2 * M := by
    have hdvd : M ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _) _
    have hlt_M : M < n := by
      have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        calc 1 < p1 ^ a1 := hp1_pow_gt1
          _ ≤ p1 ^ a1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
      calc M < M * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := lt_mul_of_one_lt_right hM_pos hgt
        _ = n := by dsimp [n]; ring
    exact hS_eq ▸ hdef_of_prop M hdvd hlt_M
  have hS1_def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) := by
    have hdvd : M * p1 ^ a1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hlt_M1 : M * p1 ^ a1 < n := by
      have hgt : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        calc 1 < p2 ^ a2 := hp2_pow_gt1
          _ ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
      calc M * p1 ^ a1 < (M * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            lt_mul_of_one_lt_right (by positivity) hgt
        _ = n := by dsimp [n]; ring
    have h := hdef_of_prop (M * p1 ^ a1) hdvd hlt_M1
    rwa [sum_divisors_mul_coprime hcop_M_p1, hS_eq, sum_divisors_prime_pow_eq_sigmaPE hp1_prime] at h
  have hS2_def : S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2) := by
    have hdvd : M * p1 ^ a1 * p2 ^ a2 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hlt_M2 : M * p1 ^ a1 * p2 ^ a2 < n := by
      have hgt : 1 < p3 ^ a3 * p4 ^ a4 :=
        lt_of_lt_of_le hp3_pow_gt1 (Nat.le_mul_of_pos_right _ (by positivity))
      calc M * p1 ^ a1 * p2 ^ a2 < (M * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4) :=
            lt_mul_of_one_lt_right (by positivity) hgt
        _ = n := by dsimp [n]; ring
    have h := hdef_of_prop (M * p1 ^ a1 * p2 ^ a2) hdvd hlt_M2
    rwa [sum_divisors_mul_coprime hcop_M1_p2, sum_divisors_mul_coprime hcop_M_p1, hS_eq,
      sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp2_prime] at h
  have hS3_def : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hdvd : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ∣ n := dvd_mul_right _ _
    have hlt_M3 : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < n :=
      lt_mul_of_one_lt_right (by positivity) hp4_pow_gt1
    have h := hdef_of_prop (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) hdvd hlt_M3
    rwa [sum_divisors_mul_coprime hcop_M2_p3, sum_divisors_mul_coprime hcop_M1_p2,
      sum_divisors_mul_coprime hcop_M_p1, hS_eq,
      sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp2_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp3_prime] at h
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ := (Nat.add_sub_of_le hab_n.le).symm
  have hΔ_mul : 106 * Δ < 2 * n := by
    have hr4 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 107) hp4_ge107 a4
    have h1 : (∑ d ∈ n.divisors, d) * 106 < 2 * n * 107 := by
      have hmul := nat_mul_lt_mul hS3_def hr4
      calc (∑ d ∈ n.divisors, d) * 106
          = (S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE p4 a4 * (107 - 1)) := by
            rw [hσ_n]; ring
        _ < 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (107 * p4 ^ a4) := hmul
        _ = 2 * n * 107 := by dsimp [n]; ring
    exact delta_mul106_of_sigma_lt hΔ_eq h1
  have ⟨hΔ_le_U9, hΔ_lt_n⟩ := delta_le_of_mul_106_10773 hU9_eq hΔ_mul
  have hΔ_gap : isGap Δ = true := by
    by_contra hng
    have hf : isGap Δ = false := Bool.eq_false_iff.mpr hng
    rcases hcov9 Δ hΔ_le_U9 hf with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hTsub (hTsum.trans_lt hΔ_lt_n)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab_n hTprop hTsum)
  have h4_dvd_σ : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hσ_n]
    refine ⟨sigmaPE 3 e3 * 2 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp [S]; ring⟩
  have hodd_n : Odd n := by
    have hM_odd : Odd M := by
      dsimp [M]
      exact ((((((by decide : Odd 3).pow).mul (by decide : Odd 7)).mul
        ((by decide : Odd 19).pow)).mul ((by decide : Odd 29).pow)).mul
        ((by decide : Odd 31).pow)).mul ((by decide : Odd 59).pow)
    dsimp [n]
    exact (((hM_odd.mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
  have hΔ_mod4 : Δ % 4 = 2 := delta_mod4_eq_two h4_dvd_σ hodd_n hΔ_eq
  have hΔ_five : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42 := eq_of_isGap_mod4 hΔ_gap hΔ_mod4
  -- Step 3: Discharge via the 8 balanced decide +kernel shards
  have hS_gt42 : 42 < S := by
    have h1 := sigmaPE_pos 19 e19
    have h2 := sigmaPE_pos 29 e29
    have h3 := sigmaPE_pos 31 e31
    have h4 := sigmaPE_pos 59 e59
    have h3s : 82 ≤ sigmaPE 3 e3 := by
      have := sigmaPE_ge_pow_add_one (by omega : 1 ≤ e3) (p := 3)
      omega
    have hprod : 1 ≤ sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
    dsimp [S]
    calc 42 < 82 * 8 := by norm_num
      _ ≤ sigmaPE 3 e3 * 8 := Nat.mul_le_mul_right 8 h3s
      _ ≤ (sigmaPE 3 e3 * 8) * (sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59) :=
          Nat.le_mul_of_pos_right _ hprod
      _ = sigmaPE 3 e3 * 8 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE 31 e31 * sigmaPE 59 e59 := by ring
  have hsz_pref : M * TAIL_MIN < LIMIT := by
    have h1 : 97 ≤ p1 ^ a1 := le_trans hp1_ge97 (base_le_pow hp1_prime.pos ha1)
    have h2 : 101 ≤ p2 ^ a2 := le_trans hp2_ge101 (base_le_pow hp2_prime.pos ha2)
    have h3 : 103 ≤ p3 ^ a3 := le_trans hp3_ge103 (base_le_pow hp3_prime.pos ha3)
    have h4 : 107 ≤ p4 ^ a4 := le_trans hp4_ge107 (base_le_pow hp4_prime.pos ha4)
    calc M * TAIL_MIN = M * 97 * 101 * 103 * 107 := by dsimp [TAIL_MIN]; ring
      _ ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3) h4
      _ < LIMIT := hn_lt
  have hchk := checkAllE3_sound he3 he19 he29 he31 he59 hsz_pref
  have hσ_eq : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ := by
    rw [← hσ_n]; exact hΔ_eq
  exact checkPrefixBody_sound hM_pos hS_gt42 hM_def hp1_prime hp1_odd hp1_ge97 ha1
    hp2_prime hp2_odd hp12 ha2 hp3_prime hp3_odd hp23 ha3 hp4_prime hp34 ha4
    hΔ_five hS1_def hS2_def hS3_def hn_lt hσ_eq hchk

end Erdos470Cutoff91H3_3_7_19_29_31_59

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 :=
  Erdos470Cutoff91H3_3_7_19_29_31_59.h3_main
