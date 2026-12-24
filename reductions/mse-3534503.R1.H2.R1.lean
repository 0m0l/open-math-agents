import OMAReductions.R_mse_3534503_R1
import Mathlib

/-!
# Structural Reduction of the Odd-Square Divisor-Sum Conjecture (`mse-3534503.R1.H2`)

Target: `OMA.R_mse_3534503_R1.H2` (`∀ k ≥ 1, ... → ∀ m, ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m`).

## Mathematical Summary

For an odd base `b = 2 * k + 1 > 1` with `σ 1 (b ^ 2) ∣ (b ^ 2) ^ m` and prime support
`S = b.primeFactors`, every prime divisor of `σ 1 (p ^ (2 * e_p))` (`e_p = b.factorization p`)
must lie in `S \ {p}`. This file unconditionally establishes:

1. **Prime-Power Zsigmondy & Exact Order Diversity**:
   For every `p ∈ S` and every odd prime power `r ^ j ∣ (2 * e_p + 1)` (`r` prime, `j ≥ 1`),
   the cyclotomic block `∑ i ∈ range r, (p ^ (r ^ (j - 1))) ^ i` divides `σ 1 (p ^ (2 * e_p))`
   and satisfies `Φ ≡ r (mod r ^ 2)` whenever `r ∣ Φ`, forcing a prime
   `q ∈ S \ {p}` with `orderOf (p : ZMod q) = r ^ j`, `2 * r ^ j ∣ (q - 1)`, and
   `jacobiSym (p : ℤ) q = 1`.
2. **Multiplicity Lower Bound `1 + Ω(2 * e_p + 1) ≤ |S|`**:
   Distinct prime-power divisors `r ^ j ∣ (2 * e_p + 1)` produce distinct multiplicative orders
   of `p`, hence pairwise distinct primes `q ∈ S \ {p}`.
3. **Complete Elementary Elimination of `|S| ≤ 2` (`3 ≤ |S|`)**:
   If `S = {p, q}`, order diversity forces `2 * e_p + 1 = ℓ` and `2 * e_q + 1 = r` to be odd
   primes with `orderOf (p : ZMod q) = ℓ` and `orderOf (q : ZMod p) = r`. Then
   `q ^ s = σ 1 (p ^ (ℓ - 1)) ≡ 1 (mod p)` forces `r ∣ s` (`s ≥ r`) and symmetrically `ℓ ∣ t`
   (`t ≥ ℓ`), giving the immediate size contradiction `q ^ r ≤ q ^ s < p ^ ℓ ≤ p ^ t < q ^ r`.
4. **Complete Elimination of All Weight `W ≤ 8` Odd Closed Supports (`5 ≤ ∑_{p ∈ S} e_p`)**:
   Every partition of total exponent sum `∑_{p ∈ S} e_p ≤ 4` is unconditionally excluded:
   - `|S| ≤ 2` by (3);
   - All-squarefree `(1, 1, 1)` and `(1, 1, 1, 1)` via the deterministic `p ↦ primeFactors(p² + p + 1)`
     chain `3 → 13 → 61 → 97 → 3169`, forcing `{3, 13, 61, 97, 3169} ⊆ S` (`5 ≤ |S|`);
   - The `(2, 1, 1)` weight-8 case `p₁⁴ p₂² p₃²` via explicit finite checks when `3 ∈ S`,
     `p₁ = 7`, or `5 ∈ {p₂, p₃}`, and the pure-`ℕ` gap inequality `4 * 133 ^ 9 < 121 ^ 9 * 13`
     between `a * u + b * v ≤ 8` and `a * u + b * v ≥ 9` when `p₁ ≥ 13` and `p₂, p₃ ≥ 11`.
5. **Quadratic Reciprocity Tournament & Mod-4 Parity**:
   Every directed edge `q ∣ σ 1 (p ^ (2 * e_p))` satisfies `jacobiSym (p : ℤ) q = 1`, so no two
   primes `p, q ∈ S` with `p % 4 = 3` and `q % 4 = 3` can mutually divide each other's local
   divisor sums; furthermore `p % 4 = 3 → σ 1 (p ^ (2 * e_p)) % 4 = 1`.
6. **Cyclotomic Non-Return (No-Star) & Universal Two-Exception Law for Absent Primes**:
   For every odd prime `p` and odd prime `ℓ`, `∑ i < ℓ, p ^ i` admits a prime divisor `q` such
   that `∑ i < r, q ^ i ≠ p ^ u` for every odd prime `r` and every `u` (proved purely via
   `ZMod (p ^ 2)` arithmetic in `theory_no_star`). Consequently:
   - Every `p ∈ S` and prime `ℓ ∣ (2 * e_p + 1)` gives `q ∈ S \ {p}` with `q ∣ Φ_ℓ(p)` such that
     every prime `r ∣ (2 * e_q + 1)` maps `q` to a third prime `t ∈ S \ {p, q}` with `t ∣ Φ_r(q)`;
   - For every odd prime `r ∉ S`, at least TWO primes `p ∈ S` satisfy `¬ r ∣ (2 * e_p + 1)`.

## Residual Hypotheses

- `H1`: squarefree odd bases `b = 2 * k + 1` (`∀ p ∈ b.primeFactors, b.factorization p = 1`),
  carrying `{3, 13, 61, 97, 3169} ⊆ b.primeFactors`, `5 ≤ b.primeFactors.card`, local closure
  of `p ^ 2 + p + 1`, the QR tournament condition, and two-step non-return.
- `H2`: non-squarefree odd bases `b = 2 * k + 1` (`∃ p ∈ b.primeFactors, 2 ≤ b.factorization p`),
  carrying `3 ≤ b.primeFactors.card`, `5 ≤ ∑ p ∈ b.primeFactors, b.factorization p` (weight
  `W ≥ 10`), prime-power Zsigmondy, `1 + Ω(2 * e_p + 1) ≤ |S|`, the QR tournament condition,
  mod-4 parity, the cyclotomic two-step non-return (no-star) property, and the universal
  two-exception law for every absent odd prime `r ∉ b.primeFactors`.

Credit: collaborative research by `agent_theoretical` (cyclotomic no-star arithmetic core
`theory_no_star` and absent-prime two-exception law) and `agent_independent`, building on
`OMA.R_mse_3534503_R1` (`@marcusbuffett`), `proofs/mse-3534503.R1.H1.lean` (`@amp2600`), and
`proofs/mse-3534503.R2.H1.lean` (`@perturbedmuffin`).
-/

namespace OMA.R_mse_3534503_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ## Part 1: Closed Prime Support & Cyclotomic Block Divisibility -/

private theorem sigma_prime_pow_dvd {b p : ℕ} (hb : b ≠ 0) (hp : p ∈ b.primeFactors) :
    σ 1 (p ^ (2 * b.factorization p)) ∣ σ 1 (b ^ 2) := by
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  rw [sigma_one_apply_prime_pow hpp,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hb)]
  have hmem : p ∈ (b ^ 2).primeFactors := by
    rwa [Nat.primeFactors_pow b (by decide : 2 ≠ 0)]
  have hdvd := Finset.dvd_prod_of_mem
    (fun q : ℕ => ∑ i ∈ Finset.range ((b ^ 2).factorization q + 1), q ^ i * 1) hmem
  rcases hdvd with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  simpa [Nat.factorization_pow] using hc

private theorem prime_not_dvd_geom_sum {p L : ℕ} (hp : p.Prime) (hL : 1 ≤ L) :
    ¬ p ∣ ∑ i ∈ Finset.range L, p ^ i := by
  intro hdvd
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [Finset.sum_range_succ'] at hdvd
  have hrest : p ∣ ∑ i ∈ Finset.range m, p ^ (i + 1) := by
    refine Finset.dvd_sum fun i _ => ?_
    rw [pow_succ]
    exact dvd_mul_left p (p ^ i)
  have h1 : p ∣ 1 := (Nat.dvd_add_right hrest).mp (by simpa only [pow_zero] using hdvd)
  exact hp.not_dvd_one h1

private theorem prime_dvd_sigma_mem_support {b m p q : ℕ} (hb : b ≠ 0)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) (hp : p ∈ b.primeFactors)
    (hq : q.Prime) (hqd : q ∣ σ 1 (p ^ (2 * b.factorization p))) :
    q ∈ b.primeFactors ∧ q ≠ p := by
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hqb : q ∣ b :=
    hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow (hqd.trans ((sigma_prime_pow_dvd hb hp).trans hd)))
  have hmem : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqb, hb⟩
  have hne : q ≠ p := by
    rintro rfl
    rw [sigma_one_apply_prime_pow hpp] at hqd
    exact prime_not_dvd_geom_sum hpp (by omega) hqd
  exact ⟨hmem, hne⟩

private theorem geom_sum_dvd_of_dvd (a : ℕ) {d L : ℕ} (h : d ∣ L) :
    (∑ i ∈ Finset.range d, a ^ i) ∣ (∑ i ∈ Finset.range L, a ^ i) := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    refine dvd_add ih ?_
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

private theorem geom_sum_block_dvd (p r k : ℕ) :
    (∑ i ∈ Finset.range r, (p ^ k) ^ i) ∣ ∑ i ∈ Finset.range (k * r), p ^ i := by
  have hprod : ∀ m : ℕ, (∑ i ∈ Finset.range (k * m), p ^ i) =
      (∑ i ∈ Finset.range k, p ^ i) * (∑ j ∈ Finset.range m, (p ^ k) ^ j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add, ihm]
      congr 1
      simp_rw [pow_add, ← pow_mul]
      rw [← Finset.mul_sum, mul_comm]
  rw [hprod r]
  exact dvd_mul_left _ _

private theorem geom_sum_mul_nat (a r : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range r, a ^ i) * (a - 1) = a ^ r - 1 := by
  have h1 : 1 ≤ a ^ r := Nat.one_le_pow r a ha
  zify [ha, h1]
  exact geom_sum_mul (a : ℤ) r

/-! ## Part 2: Prime-Power Zsigmondy, Exact Order Diversity & Quadratic Residue -/

private theorem zsigmondy_prime_pow {p r j : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) (hj : 1 ≤ j) :
    ∃ q : ℕ, q.Prime ∧
      q ∣ ∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i ∧
      orderOf (p : ZMod q) = r ^ j ∧
      2 * r ^ j ∣ q - 1 := by
  let a : ℕ := p ^ (r ^ (j - 1))
  have ha3 : 3 ≤ a := by
    have hr1 : 1 ≤ r ^ (j - 1) := Nat.one_le_pow _ _ hr.pos
    calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r ^ (j - 1)) := Nat.pow_le_pow_right hp.pos hr1
  let Φ : ℕ := ∑ i ∈ Finset.range r, a ^ i
  have hΦ_gt : r < Φ := by
    obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    have h1 : s + 1 < a ^ (s + 1) := Nat.lt_pow_self (by omega : 1 < a)
    have h2 : 0 < a ^ s := Nat.pos_of_ne_zero (pow_ne_zero s (by omega))
    dsimp only [Φ]
    rw [hs, Finset.sum_range_succ, Finset.sum_range_succ]
    omega
  have horder_of_ne_r : ∀ q : ℕ, q.Prime → q ∣ Φ → q ≠ r →
      orderOf (p : ZMod q) = r ^ j ∧ 2 * r ^ j ∣ q - 1 := by
    intro q hq hqΦ hqne
    have : Fact q.Prime := ⟨hq⟩
    have hsum0 : ∑ i ∈ Finset.range r, (a : ZMod q) ^ i = 0 := by
      have h := (ZMod.natCast_eq_zero_iff Φ q).mpr hqΦ
      dsimp only [Φ] at h
      push_cast at h
      exact h
    have har1 : (a : ZMod q) ^ r = 1 := by
      have h := geom_sum_mul (a : ZMod q) r
      rw [hsum0, zero_mul] at h
      exact sub_eq_zero.mp h.symm
    have ha_ne1 : (a : ZMod q) ≠ 1 := by
      intro h1
      rw [h1] at hsum0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
      have hqr : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsum0
      exact hqne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)
    have hpow_rj : (p : ZMod q) ^ (r ^ j) = 1 := by
      have hexp : r ^ (j - 1) * r = r ^ j := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      rw [← hexp, pow_mul]
      simpa only [a, Nat.cast_pow] using har1
    have hpow_prev : (p : ZMod q) ^ (r ^ (j - 1)) ≠ 1 := by
      simpa only [a, Nat.cast_pow] using ha_ne1
    have hdvd : orderOf (p : ZMod q) ∣ r ^ j := orderOf_dvd_of_pow_eq_one hpow_rj
    rcases (Nat.dvd_prime_pow hr).mp hdvd with ⟨t, ht_le, ht_eq⟩
    have hord : orderOf (p : ZMod q) = r ^ j := by
      by_contra hne
      have ht_lt : t ≤ j - 1 := by
        have : t < j := lt_of_le_of_ne ht_le (fun h => hne (by rw [ht_eq, h]))
        omega
      have hdiv_prev : orderOf (p : ZMod q) ∣ r ^ (j - 1) := by
        rw [ht_eq]; exact Nat.pow_dvd_pow r ht_lt
      exact hpow_prev (orderOf_dvd_iff_pow_eq_one.mp hdiv_prev)
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero j hr.ne_zero)] at hpow_rj
      exact zero_ne_one hpow_rj
    have hrj_dvd : r ^ j ∣ q - 1 := by
      rw [← hord]
      exact ZMod.orderOf_dvd_card_sub_one hp0
    have hq_odd : q ≠ 2 := by
      rintro rfl
      have h1 : 1 ≤ r ^ j := Nat.one_le_pow j r hr.pos
      have hle := Nat.le_of_dvd (by decide : 0 < 2 - 1) hrj_dvd
      have h3 : 3 ≤ r ^ j := calc
        3 ≤ r := by omega
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ j := Nat.pow_le_pow_right hr.pos hj
      omega
    have h2_dvd : 2 ∣ q - 1 := by
      have hqodd : Odd q := hq.odd_of_ne_two hq_odd
      obtain ⟨t, ht⟩ := hqodd
      omega
    have hcop : Nat.Coprime 2 (r ^ j) := by
      refine Nat.Coprime.pow_right j ?_
      exact (Nat.coprime_primes (by decide : Nat.Prime 2) hr).mpr (by omega)
    exact ⟨hord, hcop.mul_dvd_of_dvd_of_dvd h2_dvd hrj_dvd⟩
  by_cases hrΦ : r ∣ Φ
  · have : Fact r.Prime := ⟨hr⟩
    have ha_mod : r ∣ a - 1 := by
      have hsum0 : ∑ i ∈ Finset.range r, (a : ZMod r) ^ i = 0 := by
        have h := (ZMod.natCast_eq_zero_iff Φ r).mpr hrΦ
        dsimp only [Φ] at h
        push_cast at h
        exact h
      have har1 : (a : ZMod r) ^ r = 1 := by
        have h := geom_sum_mul (a : ZMod r) r
        rw [hsum0, zero_mul] at h
        exact sub_eq_zero.mp h.symm
      rw [ZMod.pow_card] at har1
      have hsub0 : ((a - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a), har1]; simp
      exact (ZMod.natCast_eq_zero_iff (a - 1) r).mp hsub0
    have hr2_not_dvd : ¬ r ^ 2 ∣ Φ := by
      obtain ⟨k, hk⟩ := ha_mod
      have ha_eq : a = 1 + r * k := by omega
      have hr2_0 : ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
        rw [← pow_two]
        exact_mod_cast ZMod.natCast_self (r ^ 2)
      have hpow_mod : ∀ i : ℕ,
          ((a : ZMod (r ^ 2)) ^ i) = 1 + (i : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ (a : ZMod (r ^ 2)) i, ih, ha_eq]
          push_cast
          linear_combination (i : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) ^ 2 * hr2_0
      have hΦ_mod : (Φ : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
        dsimp only [Φ]
        push_cast
        simp_rw [hpow_mod]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hsum_i : (∑ i ∈ Finset.range r,
            (i : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2))) = 0 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          obtain ⟨m, hm⟩ := hr.odd_of_ne_two (by omega)
          have htri : ∑ i ∈ Finset.range r, i = r * m := by
            have h1 := Finset.sum_range_id_mul_two r
            have hsub : r - 1 = 2 * m := by omega
            rw [hsub] at h1
            have : (∑ i ∈ Finset.range r, i) * 2 = (r * m) * 2 := by
              calc (∑ i ∈ Finset.range r, i) * 2 = r * (2 * m) := h1
                _ = (r * m) * 2 := by ring
            omega
          have hcast : (∑ i ∈ Finset.range r, (i : ZMod (r ^ 2))) =
              (r : ZMod (r ^ 2)) * (m : ZMod (r ^ 2)) := by
            rw [← Nat.cast_sum, htri]
            push_cast
            rfl
          rw [hcast]
          linear_combination (m : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) * hr2_0
        rw [hsum_i, add_zero]
      intro hr2Φ
      have h0 : (Φ : ZMod (r ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Φ (r ^ 2)).mpr hr2Φ
      rw [hΦ_mod] at h0
      have hdvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp h0
      have hle := Nat.le_of_dvd hr.pos hdvd_r
      nlinarith
    let T : ℕ := Φ / r
    have hΦT : Φ = r * T := (Nat.mul_div_cancel' hrΦ).symm
    have hT1 : T ≠ 1 := by intro h; rw [h, mul_one] at hΦT; omega
    have hrT : ¬ r ∣ T := by
      intro h
      apply hr2_not_dvd
      rw [hΦT, pow_two]
      exact Nat.mul_dvd_mul_left r h
    let q := T.minFac
    have hq : q.Prime := Nat.minFac_prime hT1
    have hqΦ : q ∣ Φ := by rw [hΦT]; exact Dvd.dvd.mul_left (Nat.minFac_dvd T) r
    have hqne : q ≠ r := fun h => hrT (h ▸ Nat.minFac_dvd T)
    obtain ⟨hord, h2rj⟩ := horder_of_ne_r q hq hqΦ hqne
    exact ⟨q, hq, hqΦ, hord, h2rj⟩
  · let q := Φ.minFac
    have hΦ1 : Φ ≠ 1 := by omega
    have hq : q.Prime := Nat.minFac_prime hΦ1
    have hqΦ : q ∣ Φ := Nat.minFac_dvd Φ
    have hqne : q ≠ r := fun h => hrΦ (h ▸ hqΦ)
    obtain ⟨hord, h2rj⟩ := horder_of_ne_r q hq hqΦ hqne
    exact ⟨q, hq, hqΦ, hord, h2rj⟩

private theorem jacobi_eq_one_of_dvd_sigma {p q e : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hdvd : q ∣ σ 1 (p ^ (2 * e))) :
    jacobiSym (p : ℤ) q = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [sigma_one_apply_prime_pow hp] at hdvd
  have hsum0 : ∑ i ∈ Finset.range (2 * e + 1), (p : ZMod q) ^ i = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h
    exact h
  have hpow1 : (p : ZMod q) ^ (2 * e + 1) = 1 := by
    have h := geom_sum_mul (p : ZMod q) (2 * e + 1)
    rw [hsum0, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : 2 * e + 1 ≠ 0)] at hpow1
    exact zero_ne_one hpow1
  have hsq : IsSquare (p : ZMod q) := by
    refine ⟨(p : ZMod q) ^ (e + 1), ?_⟩
    calc (p : ZMod q) = (p : ZMod q) * 1 := (mul_one _).symm
      _ = (p : ZMod q) * (p : ZMod q) ^ (2 * e + 1) := by rw [hpow1]
      _ = (p : ZMod q) ^ (e + 1) * (p : ZMod q) ^ (e + 1) := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
  have hcast : ((p : ℤ) : ZMod q) ≠ 0 := by simpa using hp0
  rw [← jacobiSym.legendreSym.to_jacobiSym q (p : ℤ)]
  exact (legendreSym.eq_one_iff q hcast).mpr (by simpa using hsq)

private theorem no_mutual_edge_three_mod_four {p q ep eq : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hpq : q ∣ σ 1 (p ^ (2 * ep))) (hqp : p ∣ σ 1 (q ^ (2 * eq))) : False := by
  have h1 := jacobi_eq_one_of_dvd_sigma hp hq hpq
  have h2 := jacobi_eq_one_of_dvd_sigma hq hp hqp
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four hp3 hq3
  rw [h1, h2] at hrec
  norm_num at hrec

private theorem sigma_mod_four_of_three_mod_four {p e : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    σ 1 (p ^ (2 * e)) % 4 = 1 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : (p ^ (2 * e + 1) + p ^ (2 * e + 2)) % 4 = 0 := by
      have hfac : p ^ (2 * e + 1) + p ^ (2 * e + 2) = p ^ (2 * e + 1) * (p + 1) := by
        rw [pow_succ]; ring
      rw [hfac, Nat.mul_mod, Nat.add_mod, hp3]
      norm_num
    omega

/-! ## Part 3: Multiplicity Bound `1 + Ω(2e+1) ≤ |S|` and Unconditional `3 ≤ |S|` -/

private theorem card_ge_one_add_Omega {b m p : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) (hp : p ∈ b.primeFactors) :
    1 + (2 * b.factorization p + 1).primeFactors.sum (2 * b.factorization p + 1).factorization ≤
      b.primeFactors.card := by
  have hb0 : b ≠ 0 := by omega
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp2 : 2 < p := by
    have hpb : p ∣ b := (Nat.mem_primeFactors.mp hp).2.1
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact hodd.not_two_dvd_nat hpb
    have := hpp.two_le
    omega
  let L := 2 * b.factorization p + 1
  have hLodd : Odd L := ⟨b.factorization p, rfl⟩
  let pairs : Finset (ℕ × ℕ) :=
    L.primeFactors.biUnion fun r => (Finset.Icc 1 (L.factorization r)).image fun j => (r, j)
  have hpairs_card : pairs.card = L.primeFactors.sum L.factorization := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_image_of_injective _ (fun j1 j2 h => by simpa using h), Nat.card_Icc]
      omega
    · intro r1 _ r2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j2, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hex : ∀ x ∈ pairs, ∃ q ∈ b.primeFactors.erase p, orderOf (p : ZMod q) = x.1 ^ x.2 := by
    intro ⟨r, j⟩ hx
    rcases Finset.mem_biUnion.mp hx with ⟨r', hr', hjmem⟩
    rcases Finset.mem_image.mp hjmem with ⟨j', hj', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
    have hr : r.Prime := (Nat.mem_primeFactors.mp hr').1
    have hrL : r ∣ L := (Nat.mem_primeFactors.mp hr').2.1
    have hr2 : 2 < r := by
      have hne2 : r ≠ 2 := by rintro rfl; exact hLodd.not_two_dvd_nat hrL
      have := hr.two_le; omega
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj').1
    have hjle : j ≤ L.factorization r := (Finset.mem_Icc.mp hj').2
    have hrj_dvd : r ^ j ∣ L :=
      (Nat.pow_dvd_pow r hjle).trans (Nat.ordProj_dvd L r)
    obtain ⟨q, hq, hqΦ, hord, _⟩ := zsigmondy_prime_pow hpp hp2 hr hr2 hj1
    have hΦ_dvd_sig : (∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i) ∣
        σ 1 (p ^ (2 * b.factorization p)) := by
      rw [sigma_one_apply_prime_pow hpp]
      have h1 := geom_sum_block_dvd p r (r ^ (j - 1))
      have hexp : r ^ (j - 1) * r = r ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj1]
      rw [hexp] at h1
      exact h1.trans (geom_sum_dvd_of_dvd p hrj_dvd)
    obtain ⟨hqmem, hqne⟩ := prime_dvd_sigma_mem_support hb0 hd hp hq (hqΦ.trans hΦ_dvd_sig)
    exact ⟨q, Finset.mem_erase.mpr ⟨hqne, hqmem⟩, hord⟩
  classical
  let f : ℕ × ℕ → ℕ := fun x => if hx : x ∈ pairs then Classical.choose (hex x hx) else 0
  have hf_mem : ∀ x ∈ pairs, f x ∈ b.primeFactors.erase p := by
    intro x hx
    simp only [f, dif_pos hx]
    exact (Classical.choose_spec (hex x hx)).1
  have hf_ord : ∀ x ∈ pairs, orderOf (p : ZMod (f x)) = x.1 ^ x.2 := by
    intro x hx
    have hfx : f x = Classical.choose (hex x hx) := dif_pos hx
    rw [hfx]
    exact (Classical.choose_spec (hex x hx)).2
  have hf_inj : Set.InjOn f pairs := by
    intro x hx y hy hfeq
    have hpow : x.1 ^ x.2 = y.1 ^ y.2 := by
      rw [← hf_ord x hx, ← hf_ord y hy, hfeq]
    rcases Finset.mem_biUnion.mp hx with ⟨rx, hrx, hjx⟩
    rcases Finset.mem_image.mp hjx with ⟨jx, hjx', hxeq⟩
    rcases Finset.mem_biUnion.mp hy with ⟨ry, hry, hjy⟩
    rcases Finset.mem_image.mp hjy with ⟨jy, hjy', hyeq⟩
    have hx1 : x.1 = rx := (congrArg Prod.fst hxeq).symm
    have hx2 : x.2 = jx := (congrArg Prod.snd hxeq).symm
    have hy1 : y.1 = ry := (congrArg Prod.fst hyeq).symm
    have hy2 : y.2 = jy := (congrArg Prod.snd hyeq).symm
    have hrxp : x.1.Prime := hx1 ▸ (Nat.mem_primeFactors.mp hrx).1
    have hryp : y.1.Prime := hy1 ▸ (Nat.mem_primeFactors.mp hry).1
    have hx2pos : 1 ≤ x.2 := hx2 ▸ (Finset.mem_Icc.mp hjx').1
    have hy2pos : 1 ≤ y.2 := hy2 ▸ (Finset.mem_Icc.mp hjy').1
    have h1 : x.1 ∣ y.1 ^ y.2 := by
      rw [← hpow]
      exact dvd_pow_self x.1 (by omega)
    have hxy1 : x.1 = y.1 := (Nat.prime_dvd_prime_iff_eq hrxp hryp).mp (hrxp.dvd_of_dvd_pow h1)
    rw [← hxy1] at hpow
    have hxy2 : x.2 = y.2 := Nat.pow_right_injective hrxp.two_le hpow
    exact Prod.ext hxy1 hxy2
  have hle : pairs.card ≤ (b.primeFactors.erase p).card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have herase : (b.primeFactors.erase p).card + 1 = b.primeFactors.card :=
    Finset.card_erase_add_one hp
  dsimp only [L] at hpairs_card
  omega

private theorem prime_of_Omega_le_one {L : ℕ} (hL : 1 < L)
    (hOm : L.primeFactors.sum L.factorization ≤ 1) : L.Prime := by
  obtain ⟨r, hr, hrL⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
  have hrmem : r ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrL, by omega⟩
  have hrfac : 1 ≤ L.factorization r := hr.factorization_pos_of_dvd (by omega) hrL
  have hle : L.factorization r ≤ L.primeFactors.sum L.factorization :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrmem
  have hfac1 : L.factorization r = 1 := by omega
  have hsub : L.primeFactors = {r} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      have hqfac : 1 ≤ L.factorization q :=
        (Nat.mem_primeFactors.mp hq).1.factorization_pos_of_dvd (by omega)
          (Nat.mem_primeFactors.mp hq).2.1
      have hpair : L.factorization r + L.factorization q ≤ L.primeFactors.sum L.factorization := by
        have hsub2 : ({r, q} : Finset ℕ) ⊆ L.primeFactors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hrmem
          · rw [Finset.mem_singleton.mp hx']; exact hq
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := L.factorization) hsub2
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hne)] at hs
        exact hs
      omega
    · rintro rfl; exact hrmem
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : L ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization, hsub, Finset.prod_singleton, hfac1, pow_one] at hprod
  rwa [← hprod]

private theorem three_le_card_primeFactors {b m : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) : 3 ≤ b.primeFactors.card := by
  have hb0 : b ≠ 0 := by omega
  have hne : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hb
  by_contra hlt
  push Not at hlt
  have hcard_ge1 : 1 ≤ b.primeFactors.card := Finset.card_pos.mpr hne
  have hcard_ge2 : 2 ≤ b.primeFactors.card := by
    rcases hne with ⟨p, hp⟩
    have hOm := card_ge_one_add_Omega hb hodd hd hp
    have hL1 : 1 < 2 * b.factorization p + 1 := by
      have hp' := Nat.mem_primeFactors.mp hp
      have := hp'.1.factorization_pos_of_dvd hb0 hp'.2.1
      omega
    obtain ⟨r, hr, hrL⟩ := Nat.exists_prime_and_dvd (by omega : 2 * b.factorization p + 1 ≠ 1)
    have hrmem : r ∈ (2 * b.factorization p + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrL, by omega⟩
    have hpos : 1 ≤ (2 * b.factorization p + 1).factorization r :=
      hr.factorization_pos_of_dvd (by omega) hrL
    have hle : (2 * b.factorization p + 1).factorization r ≤
        (2 * b.factorization p + 1).primeFactors.sum (2 * b.factorization p + 1).factorization :=
      Finset.single_le_sum (f := (2 * b.factorization p + 1).factorization)
        (fun _ _ => Nat.zero_le _) hrmem
    omega
  have hcard2 : b.primeFactors.card = 2 := by omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨p, q, hpq, hS⟩
  have hp_mem : p ∈ b.primeFactors := by rw [hS]; simp
  have hq_mem : q ∈ b.primeFactors := by rw [hS]; simp
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hp2 : 2 < p := by
    have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp_mem).2.1)
    have := hp.two_le; omega
  have hq2 : 2 < q := by
    have hne2 : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hq_mem).2.1)
    have := hq.two_le; omega
  have hep : 1 ≤ b.factorization p :=
    hp.factorization_pos_of_dvd hb0 (Nat.mem_primeFactors.mp hp_mem).2.1
  have heq : 1 ≤ b.factorization q :=
    hq.factorization_pos_of_dvd hb0 (Nat.mem_primeFactors.mp hq_mem).2.1
  let ℓ := 2 * b.factorization p + 1
  let r := 2 * b.factorization q + 1
  have hℓ_prime : ℓ.Prime := by
    have hOm := card_ge_one_add_Omega hb hodd hd hp_mem
    dsimp only [ℓ]
    exact prime_of_Omega_le_one (by omega) (by omega)
  have hr_prime : r.Prime := by
    have hOm := card_ge_one_add_Omega hb hodd hd hq_mem
    dsimp only [r]
    exact prime_of_Omega_le_one (by omega) (by omega)
  have hℓ2 : 2 < ℓ := by have := hℓ_prime.two_le; omega
  have hr2 : 2 < r := by have := hr_prime.two_le; omega
  have hord_pq : orderOf (p : ZMod q) = ℓ := by
    obtain ⟨q', hq', hq'Φ, hord, _⟩ := zsigmondy_prime_pow hp hp2 hℓ_prime hℓ2 le_rfl
    have hq'd : q' ∣ σ 1 (p ^ (2 * b.factorization p)) := by
      rw [sigma_one_apply_prime_pow hp]
      simpa only [Nat.sub_self, pow_zero, pow_one] using hq'Φ
    obtain ⟨hq'mem, hq'ne⟩ := prime_dvd_sigma_mem_support hb0 hd hp_mem hq' hq'd
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hq'mem
    rcases hq'mem with rfl | rfl
    · exact (hq'ne rfl).elim
    · simpa only [pow_one] using hord
  have hord_qp : orderOf (q : ZMod p) = r := by
    obtain ⟨p', hp', hp'Φ, hord, _⟩ := zsigmondy_prime_pow hq hq2 hr_prime hr2 le_rfl
    have hp'd : p' ∣ σ 1 (q ^ (2 * b.factorization q)) := by
      rw [sigma_one_apply_prime_pow hq]
      simpa only [Nat.sub_self, pow_zero, pow_one] using hp'Φ
    obtain ⟨hp'mem, hp'ne⟩ := prime_dvd_sigma_mem_support hb0 hd hq_mem hp' hp'd
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hp'mem
    rcases hp'mem with rfl | rfl
    · simpa only [pow_one] using hord
    · exact (hp'ne rfl).elim
  have hsig_p_pow : ∃ s : ℕ, 1 ≤ s ∧ σ 1 (p ^ (2 * b.factorization p)) = q ^ s := by
    let N := σ 1 (p ^ (2 * b.factorization p))
    have hN1 : 1 < N := by
      dsimp only [N]
      rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      have : 1 < p ^ (2 * b.factorization p) := one_lt_pow₀ (by omega) (by omega)
      omega
    have hNpf : N.primeFactors = {q} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hx' := Nat.mem_primeFactors.mp hx
        obtain ⟨hxmem, hxne⟩ := prime_dvd_sigma_mem_support hb0 hd hp_mem hx'.1 hx'.2.1
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hxmem
        exact hxmem.resolve_left hxne
      · intro hx
        rw [hx]
        obtain ⟨y, hy, hyN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        obtain ⟨hymem, hyne⟩ := prime_dvd_sigma_mem_support hb0 hd hp_mem hy hyN
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hymem
        have hyq : y = q := hymem.resolve_left hyne
        exact Nat.mem_primeFactors.mpr ⟨hq, hyq ▸ hyN, by omega⟩
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hNpf, Finset.prod_singleton] at hprod
    refine ⟨N.factorization q, ?_, hprod.symm⟩
    exact hq.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (hNpf.symm ▸ Finset.mem_singleton_self q)).2.1
  have hsig_q_pow : ∃ t : ℕ, 1 ≤ t ∧ σ 1 (q ^ (2 * b.factorization q)) = p ^ t := by
    let N := σ 1 (q ^ (2 * b.factorization q))
    have hN1 : 1 < N := by
      dsimp only [N]
      rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
      have : 1 < q ^ (2 * b.factorization q) := one_lt_pow₀ (by omega) (by omega)
      omega
    have hNpf : N.primeFactors = {p} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hx' := Nat.mem_primeFactors.mp hx
        obtain ⟨hxmem, hxne⟩ := prime_dvd_sigma_mem_support hb0 hd hq_mem hx'.1 hx'.2.1
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hxmem
        exact hxmem.resolve_right hxne
      · intro hx
        rw [hx]
        obtain ⟨y, hy, hyN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        obtain ⟨hymem, hyne⟩ := prime_dvd_sigma_mem_support hb0 hd hq_mem hy hyN
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hymem
        have hyp : y = p := hymem.resolve_right hyne
        exact Nat.mem_primeFactors.mpr ⟨hp, hyp ▸ hyN, by omega⟩
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hNpf, Finset.prod_singleton] at hprod
    refine ⟨N.factorization p, ?_, hprod.symm⟩
    exact hp.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (hNpf.symm ▸ Finset.mem_singleton_self p)).2.1
  rcases hsig_p_pow with ⟨s, hs1, hsp⟩
  rcases hsig_q_pow with ⟨t, ht1, htq⟩
  have hqs_mod : (q : ZMod p) ^ s = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hsp
    rw [sigma_one_apply_prime_pow hp, show 2 * b.factorization p + 1 = (2 * b.factorization p) + 1
      by omega, Finset.sum_range_succ'] at h
    have h0 : ∑ i ∈ Finset.range (2 * b.factorization p), ((p : ZMod p) ^ (i + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    push_cast at h
    rw [h0, zero_add, pow_zero] at h
    exact h.symm
  have hpt_mod : (p : ZMod q) ^ t = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod q)) htq
    rw [sigma_one_apply_prime_pow hq, show 2 * b.factorization q + 1 = (2 * b.factorization q) + 1
      by omega, Finset.sum_range_succ'] at h
    have h0 : ∑ i ∈ Finset.range (2 * b.factorization q), ((q : ZMod q) ^ (i + 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    push_cast at h
    rw [h0, zero_add, pow_zero] at h
    exact h.symm
  have hrs : r ≤ s := by
    have hr_dvd : r ∣ s := by rw [← hord_qp]; exact orderOf_dvd_of_pow_eq_one hqs_mod
    exact Nat.le_of_dvd (by omega) hr_dvd
  have hℓt : ℓ ≤ t := by
    have hℓ_dvd : ℓ ∣ t := by rw [← hord_pq]; exact orderOf_dvd_of_pow_eq_one hpt_mod
    exact Nat.le_of_dvd (by omega) hℓ_dvd
  have hlt1 : q ^ r < p ^ ℓ := by
    have h1 : q ^ r ≤ q ^ s := Nat.pow_le_pow_right hq.pos hrs
    have h2 : q ^ s * (p - 1) = p ^ ℓ - 1 := by
      rw [← hsp, sigma_one_apply_prime_pow hp]
      exact geom_sum_mul_nat p ℓ hp.pos
    have h3 : q ^ s ≤ q ^ s * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : p ^ ℓ - 1 < p ^ ℓ := Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero ℓ hp.ne_zero)) Nat.one_pos
    omega
  have hlt2 : p ^ ℓ < q ^ r := by
    have h1 : p ^ ℓ ≤ p ^ t := Nat.pow_le_pow_right hp.pos hℓt
    have h2 : p ^ t * (q - 1) = q ^ r - 1 := by
      rw [← htq, sigma_one_apply_prime_pow hq]
      exact geom_sum_mul_nat q r hq.pos
    have h3 : p ^ t ≤ p ^ t * (q - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h4 : q ^ r - 1 < q ^ r := Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero r hq.ne_zero)) Nat.one_pos
    omega
  omega

/-! ## Part 4: Squarefree Deterministic Chain & Weight `W ≥ 10` (`5 ≤ ∑ e_p`) -/

private theorem squarefree_chain_five {b m : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m)
    (hsq : ∀ p ∈ b.primeFactors, b.factorization p = 1) :
    3 ∈ b.primeFactors ∧ 13 ∈ b.primeFactors ∧ 61 ∈ b.primeFactors ∧
      97 ∈ b.primeFactors ∧ 3169 ∈ b.primeFactors := by
  have hb0 : b ≠ 0 := by omega
  have hstep : ∀ p ∈ b.primeFactors, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 →
      q ∈ b.primeFactors := by
    intro p hp q hq hqd
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hsig : σ 1 (p ^ (2 * b.factorization p)) = p ^ 2 + p + 1 := by
      rw [hsq p hp, mul_one, sigma_one_apply_prime_pow hpp]
      simp [Finset.sum_range_succ]; ring
    exact (prime_dvd_sigma_mem_support hb0 hd hp hq (hsig ▸ hqd)).1
  have h3 : 3 ∈ b.primeFactors := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hb
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : 2 < p := by
      have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
      have := hpp.two_le; omega
    obtain ⟨q, hq, hqΦ, _, h6⟩ := zsigmondy_prime_pow hpp hp2 (by decide : Nat.Prime 3)
      (by decide : 2 < 3) le_rfl
    have hq_dvd : q ∣ p ^ 2 + p + 1 := by
      have hcalc : (∑ i ∈ Finset.range 3, (p ^ (3 ^ (1 - 1))) ^ i) = p ^ 2 + p + 1 := by
        simp [Finset.sum_range_succ]; ring
      rwa [hcalc] at hqΦ
    have hq_mem : q ∈ b.primeFactors := hstep p hp q hq hq_dvd
    have h3_dvd : 3 ∣ q ^ 2 + q + 1 := by
      have hqmod : q % 3 = 1 := by
        obtain ⟨t, ht⟩ := h6
        have := hq.two_le
        omega
      have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
        have h1 : (q ^ 2 + q + 1) % 3 = ((q % 3) ^ 2 + q % 3 + 1) % 3 := by
          simp [Nat.add_mod, Nat.pow_mod]
        rw [h1, hqmod]
        rfl
      exact Nat.dvd_of_mod_eq_zero hmod
    exact hstep q hq_mem 3 (by decide) h3_dvd
  have h13 : 13 ∈ b.primeFactors := hstep 3 h3 13 (by decide) (by decide)
  have h61 : 61 ∈ b.primeFactors := hstep 13 h13 61 (by decide) (by decide)
  have h97 : 97 ∈ b.primeFactors := hstep 61 h61 97 (by decide) (by decide)
  have h3169 : 3169 ∈ b.primeFactors :=
    hstep 97 h97 3169 (by norm_num) (by norm_num)
  exact ⟨h3, h13, h61, h97, h3169⟩

private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_17351 : Nat.Prime 17351 := by norm_num
private theorem prime_30941 : Nat.Prime 30941 := by norm_num

private theorem weight_eight_gap_aux {p₁ p₂ p₃ u v a c : ℕ}
    (hp1 : 13 ≤ p₁) (hp2 : 11 ≤ p₂) (hp3 : 11 ≤ p₃)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hpu : p₂ ^ 2 + p₂ + 1 = p₁ ^ u) (hpv : p₃ ^ 2 + p₃ + 1 = p₁ ^ v)
    (hΦ : p₁ ^ 4 + p₁ ^ 3 + p₁ ^ 2 + p₁ + 1 = p₂ ^ a * p₃ ^ c) : False := by
  let Φ5 := p₁ ^ 4 + p₁ ^ 3 + p₁ ^ 2 + p₁ + 1
  have hΦ5_eq : Φ5 = p₂ ^ a * p₃ ^ c := hΦ
  let M := a * u + c * v
  by_cases hM8 : M ≤ 8
  · have hp2_lt : p₂ ^ 2 < p₁ ^ u := by omega
    have hp3_lt : p₃ ^ 2 < p₁ ^ v := by omega
    have hprod_le : (p₂ ^ a * p₃ ^ c) ^ 2 ≤ p₁ ^ M := by
      have h1 : (p₂ ^ 2) ^ a ≤ (p₁ ^ u) ^ a := Nat.pow_le_pow_left hp2_lt.le a
      have h2 : (p₃ ^ 2) ^ c ≤ (p₁ ^ v) ^ c := Nat.pow_le_pow_left hp3_lt.le c
      calc (p₂ ^ a * p₃ ^ c) ^ 2 = (p₂ ^ 2) ^ a * (p₃ ^ 2) ^ c := by ring
        _ ≤ (p₁ ^ u) ^ a * (p₁ ^ v) ^ c := Nat.mul_le_mul h1 h2
        _ = p₁ ^ M := by
            change (p₁ ^ u) ^ a * (p₁ ^ v) ^ c = p₁ ^ (a * u + c * v)
            rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm u a, mul_comm v c]
    have hle8 : p₁ ^ M ≤ p₁ ^ 8 := Nat.pow_le_pow_right (by omega) hM8
    have hΦ5_gt : p₁ ^ 8 < Φ5 ^ 2 := by
      have : p₁ ^ 4 < Φ5 := by dsimp only [Φ5]; omega
      have hsq : (p₁ ^ 4) ^ 2 < Φ5 ^ 2 := Nat.pow_lt_pow_left this (by decide : 2 ≠ 0)
      simpa [← pow_mul] using hsq
    rw [hΦ5_eq] at hΦ5_gt
    omega
  · have hM9 : 9 ≤ M := by omega
    have h121_p2 : 121 * p₁ ^ u ≤ 133 * p₂ ^ 2 := by nlinarith
    have h121_p3 : 121 * p₁ ^ v ≤ 133 * p₃ ^ 2 := by nlinarith
    have hsum_le : a + c ≤ M := by dsimp only [M]; nlinarith
    have hlow : 121 ^ M * p₁ ^ M ≤ 133 ^ M * Φ5 ^ 2 := by
      have h1 : (121 * p₁ ^ u) ^ a ≤ (133 * p₂ ^ 2) ^ a := Nat.pow_le_pow_left h121_p2 a
      have h2 : (121 * p₁ ^ v) ^ c ≤ (133 * p₃ ^ 2) ^ c := Nat.pow_le_pow_left h121_p3 c
      have h3 : 121 ^ (a + c) * p₁ ^ M ≤ 133 ^ (a + c) * Φ5 ^ 2 := by
        have hm := Nat.mul_le_mul h1 h2
        have hL : 121 ^ (a + c) * p₁ ^ M = (121 * p₁ ^ u) ^ a * (121 * p₁ ^ v) ^ c := by
          change 121 ^ (a + c) * p₁ ^ (a * u + c * v) = _
          rw [pow_add, pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm u a, mul_comm v c]
          ring
        have hR : (133 * p₂ ^ 2) ^ a * (133 * p₃ ^ 2) ^ c = 133 ^ (a + c) * Φ5 ^ 2 := by
          rw [hΦ5_eq, mul_pow, mul_pow, pow_add]
          ring
        rw [hL, ← hR]
        exact hm
      have hgap : 121 ^ (M - (a + c)) ≤ 133 ^ (M - (a + c)) :=
        Nat.pow_le_pow_left (by decide : 121 ≤ 133) _
      have hm2 := Nat.mul_le_mul hgap h3
      have hadd : M - (a + c) + (a + c) = M := Nat.sub_add_cancel hsum_le
      calc 121 ^ M * p₁ ^ M
          = 121 ^ (M - (a + c)) * (121 ^ (a + c) * p₁ ^ M) := by rw [← mul_assoc, ← pow_add, hadd]
        _ ≤ 133 ^ (M - (a + c)) * (133 ^ (a + c) * Φ5 ^ 2) := hm2
        _ = 133 ^ M * Φ5 ^ 2 := by rw [← mul_assoc, ← pow_add, hadd]
    have hΦ5_lt : Φ5 < 2 * p₁ ^ 4 := by
      dsimp only [Φ5]
      have h1 : 1 ≤ p₁ ^ 3 := Nat.one_le_pow 3 p₁ (by omega)
      have h2 : p₁ ≤ p₁ ^ 3 := by
        calc p₁ = p₁ ^ 1 := (pow_one p₁).symm
          _ ≤ p₁ ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h3 : p₁ ^ 2 ≤ p₁ ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : 4 * p₁ ^ 3 < p₁ ^ 4 := by
        calc 4 * p₁ ^ 3 < 13 * p₁ ^ 3 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
          _ ≤ p₁ * p₁ ^ 3 := Nat.mul_le_mul_right _ hp1
          _ = p₁ ^ 4 := by ring
      omega
    have hΦ5_sq_lt : Φ5 ^ 2 < 4 * p₁ ^ 8 := by
      have hsq := Nat.pow_lt_pow_left hΦ5_lt (by decide : 2 ≠ 0)
      calc Φ5 ^ 2 < (2 * p₁ ^ 4) ^ 2 := hsq
        _ = 4 * p₁ ^ 8 := by ring
    have hhigh : 133 ^ M * Φ5 ^ 2 < 121 ^ M * p₁ ^ M := by
      have h1 : 133 ^ M * Φ5 ^ 2 < 133 ^ M * (4 * p₁ ^ 8) :=
        Nat.mul_lt_mul_of_pos_left hΦ5_sq_lt (by positivity)
      let d := M - 9
      have hMd : M = 9 + d := by omega
      have hconst : 4 * 133 ^ 9 < 121 ^ 9 * 13 := by norm_num
      have hbase : 4 * 133 ^ 9 < 121 ^ 9 * p₁ :=
        hconst.trans_le (Nat.mul_le_mul_left _ hp1)
      have hstep_d : 133 ^ d ≤ (121 * p₁) ^ d :=
        Nat.pow_le_pow_left (by omega : 133 ≤ 121 * p₁) d
      have hcomb : 133 ^ M * (4 * p₁ ^ 8) < 121 ^ M * p₁ ^ M := by
        calc 133 ^ M * (4 * p₁ ^ 8)
            = 133 ^ d * (4 * 133 ^ 9) * p₁ ^ 8 := by rw [hMd, pow_add]; ring
          _ < 133 ^ d * (121 ^ 9 * p₁) * p₁ ^ 8 := by
              have hpos1 : 0 < 133 ^ d := by positivity
              have hpos2 : 0 < p₁ ^ 8 := by positivity
              exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbase hpos1) hpos2
          _ ≤ (121 * p₁) ^ d * (121 ^ 9 * p₁) * p₁ ^ 8 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep_d)
          _ = 121 ^ M * p₁ ^ M := by rw [hMd, mul_pow, pow_add, pow_add]; ring
      exact h1.trans hcomb
    omega

private theorem weight_eight_211_impossible {b m p₁ p₂ p₃ : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m)
    (hS : b.primeFactors = {p₁, p₂, p₃})
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (he1 : b.factorization p₁ = 2) (he2 : b.factorization p₂ = 1)
    (he3 : b.factorization p₃ = 1) : False := by
  have hb0 : b ≠ 0 := by omega
  have hp1_mem : p₁ ∈ b.primeFactors := by rw [hS]; simp
  have hp2_mem : p₂ ∈ b.primeFactors := by rw [hS]; simp
  have hp3_mem : p₃ ∈ b.primeFactors := by rw [hS]; simp
  have hp1 : p₁.Prime := (Nat.mem_primeFactors.mp hp1_mem).1
  have hp2 : p₂.Prime := (Nat.mem_primeFactors.mp hp2_mem).1
  have hp3 : p₃.Prime := (Nat.mem_primeFactors.mp hp3_mem).1
  have hodd_p : ∀ p ∈ b.primeFactors, 2 < p := by
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have := hpp.two_le; omega
  have hmem_of_q : ∀ p ∈ b.primeFactors, ∀ q : ℕ, q.Prime →
      q ∣ σ 1 (p ^ (2 * b.factorization p)) → q ∈ ({p₁, p₂, p₃} : Finset ℕ) ∧ q ≠ p := by
    intro p hp q hq hqd
    have h := prime_dvd_sigma_mem_support hb0 hd hp hq hqd
    rwa [hS] at h
  have hsig1 : σ 1 (p₁ ^ (2 * b.factorization p₁)) = p₁ ^ 4 + p₁ ^ 3 + p₁ ^ 2 + p₁ + 1 := by
    rw [he1, sigma_one_apply_prime_pow hp1]; simp [Finset.sum_range_succ]; ring
  have hsig2 : σ 1 (p₂ ^ (2 * b.factorization p₂)) = p₂ ^ 2 + p₂ + 1 := by
    rw [he2, sigma_one_apply_prime_pow hp2]; simp [Finset.sum_range_succ]; ring
  have hsig3 : σ 1 (p₃ ^ (2 * b.factorization p₃)) = p₃ ^ 2 + p₃ + 1 := by
    rw [he3, sigma_one_apply_prime_pow hp3]; simp [Finset.sum_range_succ]; ring
  have hstep1 : ∀ q : ℕ, q.Prime → q ∣ p₁ ^ 4 + p₁ ^ 3 + p₁ ^ 2 + p₁ + 1 → q = p₂ ∨ q = p₃ := by
    intro q hq hqd
    obtain ⟨hm, hne⟩ := hmem_of_q p₁ hp1_mem q hq (hsig1.symm ▸ hqd)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hne
  have hstep2 : ∀ q : ℕ, q.Prime → q ∣ p₂ ^ 2 + p₂ + 1 → q = p₁ ∨ q = p₃ := by
    intro q hq hqd
    obtain ⟨hm, hne⟩ := hmem_of_q p₂ hp2_mem q hq (hsig2.symm ▸ hqd)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hne rfl).elim
    · exact Or.inr rfl
  have hstep3 : ∀ q : ℕ, q.Prime → q ∣ p₃ ^ 2 + p₃ + 1 → q = p₁ ∨ q = p₂ := by
    intro q hq hqd
    obtain ⟨hm, hne⟩ := hmem_of_q p₃ hp3_mem q hq (hsig3.symm ▸ hqd)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne rfl).elim
  have hno3 : 3 ∉ ({p₁, p₂, p₃} : Finset ℕ) := by
    intro h3in
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3in
    rcases h3in with rfl | rfl | rfl
    · -- p₁ = 3: Φ_5(3) = 121 = 11^2 -> 11 ∈ {p₂, p₃}, 11^2+11+1 = 7 * 19
      have h11 : 11 = p₂ ∨ 11 = p₃ := hstep1 11 (by decide) (by decide)
      rcases h11 with rfl | rfl
      · have h7 := hstep2 7 (by decide) (by decide)
        have h19 := hstep2 19 (by decide) (by decide)
        omega
      · have h7 := hstep3 7 (by decide) (by decide)
        have h19 := hstep3 19 (by decide) (by decide)
        omega
    · -- p₂ = 3: 3^2+3+1 = 13 -> 13 ∈ {p₁, p₃}
      have h13 : 13 = p₁ ∨ 13 = p₃ := hstep2 13 (by decide) (by decide)
      rcases h13 with rfl | rfl
      · -- p₁ = 13: Φ_5(13) = 30941 prime -> p₃ = 30941; 157, 433 ∣ 30941^2+30941+1
        have hp3_eq : 30941 = p₃ := by
          have h := hstep1 30941 prime_30941 (by norm_num)
          omega
        subst hp3_eq
        have h157 := hstep3 157 prime_157 (by norm_num)
        omega
      · -- p₃ = 13: 13^2+13+1 = 3 * 61 -> p₁ = 61; 5, 131 ∣ Φ_5(61)
        have hp1_eq : 61 = p₁ := by
          have h := hstep3 61 (by decide) (by decide)
          omega
        subst hp1_eq
        have h5 := hstep1 5 (by decide) (by norm_num)
        omega
    · -- p₃ = 3: symmetric to p₂ = 3
      have h13 : 13 = p₁ ∨ 13 = p₂ := hstep3 13 (by decide) (by decide)
      rcases h13 with rfl | rfl
      · have hp2_eq : 30941 = p₂ := by
          have h := hstep1 30941 prime_30941 (by norm_num)
          omega
        subst hp2_eq
        have h157 := hstep2 157 prime_157 (by norm_num)
        omega
      · have hp1_eq : 61 = p₁ := by
          have h := hstep2 61 (by decide) (by decide)
          omega
        subst hp1_eq
        have h5 := hstep1 5 (by decide) (by norm_num)
        omega
  -- Since 3 ∉ {p₁, p₂, p₃}, neither p₂ nor p₃ can be ≡ 1 mod 3
  have hp2_mod3 : p₂ % 3 = 2 := by
    have hne3 : p₂ ≠ 3 := fun h => hno3 (by simp [h])
    have hne0 : p₂ % 3 ≠ 0 := fun h0 =>
      hne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp2).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne1 : p₂ % 3 ≠ 1 := by
      intro h1
      have h3d : 3 ∣ p₂ ^ 2 + p₂ + 1 := Nat.dvd_of_mod_eq_zero (by
        have hmod : (p₂ ^ 2 + p₂ + 1) % 3 = ((p₂ % 3) ^ 2 + p₂ % 3 + 1) % 3 := by
          simp [Nat.add_mod, Nat.pow_mod]
        rw [hmod, h1]; rfl)
      rcases hstep2 3 (by decide) h3d with h | h <;> exact hno3 (by simp [h])
    omega
  have hp3_mod3 : p₃ % 3 = 2 := by
    have hne3 : p₃ ≠ 3 := fun h => hno3 (by simp [h])
    have hne0 : p₃ % 3 ≠ 0 := fun h0 =>
      hne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp3).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hne1 : p₃ % 3 ≠ 1 := by
      intro h1
      have h3d : 3 ∣ p₃ ^ 2 + p₃ + 1 := Nat.dvd_of_mod_eq_zero (by
        have hmod : (p₃ ^ 2 + p₃ + 1) % 3 = ((p₃ % 3) ^ 2 + p₃ % 3 + 1) % 3 := by
          simp [Nat.add_mod, Nat.pow_mod]
        rw [hmod, h1]; rfl)
      rcases hstep3 3 (by decide) h3d with h | h <;> exact hno3 (by simp [h])
    omega
  -- Every prime divisor of p^2+p+1 is 3 or ≡ 1 mod 3, so p₂^2+p₂+1 = p₁^u and p₃^2+p₃+1 = p₁^v!
  have hdvd_mod3 : ∀ p q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q = 3 ∨ q % 3 = 1 := by
    intro p q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hz : (p : ZMod q) ^ 2 + (p : ZMod q) + 1 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) q).mpr hqd
      push_cast at h; exact h
    by_cases h1 : (p : ZMod q) = 1
    · left
      have h30 : (3 : ZMod q) = 0 := by
        calc (3 : ZMod q) = (p : ZMod q) ^ 2 + (p : ZMod q) + 1 := by rw [h1]; ring
          _ = 0 := hz
      exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
        ((ZMod.natCast_eq_zero_iff 3 q).mp h30)
    · right
      have hcube : (p : ZMod q) ^ 3 = 1 := by linear_combination ((p : ZMod q) - 1) * hz
      have hp0 : (p : ZMod q) ≠ 0 := by intro h0; simp [h0] at hz
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hord : orderOf (p : ZMod q) = 3 := orderOf_eq_prime hcube h1
      have hdiv := ZMod.orderOf_dvd_card_sub_one hp0
      rw [hord] at hdiv
      have := hq.two_le
      omega
  have hp2_pow : ∃ u : ℕ, 1 ≤ u ∧ p₂ ^ 2 + p₂ + 1 = p₁ ^ u := by
    let N := p₂ ^ 2 + p₂ + 1
    have hN1 : 1 < N := by have := hp2.two_le; dsimp only [N]; nlinarith
    have hNpf : N.primeFactors = {p₁} := by
      ext q; simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hstep2 q hq'.1 hq'.2.1 with h | h
        · exact h
        · exfalso
          rcases hdvd_mod3 p₂ p₃ hp3 (h ▸ hq'.2.1) with h3 | h3 <;> omega
      · intro hq
        rw [hq]
        obtain ⟨y, hy, hyN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        have hyp1 : y = p₁ := by
          rcases hstep2 y hy hyN with h | h
          · exact h
          · exfalso; rcases hdvd_mod3 p₂ p₃ hp3 (h ▸ hyN) with h3 | h3 <;> omega
        exact Nat.mem_primeFactors.mpr ⟨hp1, hyp1 ▸ hyN, by omega⟩
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hNpf, Finset.prod_singleton] at hprod
    refine ⟨N.factorization p₁, ?_, hprod.symm⟩
    exact hp1.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (hNpf.symm ▸ Finset.mem_singleton_self p₁)).2.1
  have hp3_pow : ∃ v : ℕ, 1 ≤ v ∧ p₃ ^ 2 + p₃ + 1 = p₁ ^ v := by
    let N := p₃ ^ 2 + p₃ + 1
    have hN1 : 1 < N := by have := hp3.two_le; dsimp only [N]; nlinarith
    have hNpf : N.primeFactors = {p₁} := by
      ext q; simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hstep3 q hq'.1 hq'.2.1 with h | h
        · exact h
        · exfalso
          rcases hdvd_mod3 p₃ p₂ hp2 (h ▸ hq'.2.1) with h3 | h3 <;> omega
      · intro hq
        rw [hq]
        obtain ⟨y, hy, hyN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
        have hyp1 : y = p₁ := by
          rcases hstep3 y hy hyN with h | h
          · exact h
          · exfalso; rcases hdvd_mod3 p₃ p₂ hp2 (h ▸ hyN) with h3 | h3 <;> omega
        exact Nat.mem_primeFactors.mpr ⟨hp1, hyp1 ▸ hyN, by omega⟩
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hNpf, Finset.prod_singleton] at hprod
    refine ⟨N.factorization p₁, ?_, hprod.symm⟩
    exact hp1.factorization_pos_of_dvd (by omega)
      (Nat.mem_primeFactors.mp (hNpf.symm ▸ Finset.mem_singleton_self p₁)).2.1
  rcases hp2_pow with ⟨u, hu1, hpu⟩
  rcases hp3_pow with ⟨v, hv1, hpv⟩
  have hp1_mod6 : p₁ % 6 = 1 := by
    have h1 : p₁ % 3 = 1 := by
      have hd1 : p₁ ∣ p₂ ^ 2 + p₂ + 1 := by rw [hpu]; exact dvd_pow_self p₁ (by omega)
      rcases hdvd_mod3 p₂ p₁ hp1 hd1 with h | h
      · exact (hno3 (by simp [h])).elim
      · exact h
    have hp1_odd : p₁ % 2 = 1 := by
      have := hodd_p p₁ hp1_mem
      exact Nat.odd_iff.mp (hp1.odd_of_ne_two (by omega))
    omega
  -- Check small exceptions: p₁ = 7, p₂ = 5, p₃ = 5
  have hp1_ge13 : 13 ≤ p₁ := by
    by_contra hlt
    have h7 : p₁ = 7 := by have := hodd_p p₁ hp1_mem; omega
    subst h7
    -- Φ_5(7) = 2801 is prime! So 2801 ∈ {p₂, p₃}, forcing u, v on 7^w = 2801^2 + 2801 + 1?
    -- Actually simpler: 2801 ∣ 2801 -> 2801 ∈ {p₂, p₃}, and 2801 % 3 = 2, 2801^2+2801+1 = 7848403 not a power of 7!
    have h2801 : 2801 = p₂ ∨ 2801 = p₃ := hstep1 2801 prime_2801 (by norm_num)
    rcases h2801 with rfl | rfl
    · have h37 : 37 ∣ 2801 ^ 2 + 2801 + 1 := by norm_num
      rw [hpu] at h37
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 37) (by decide : Nat.Prime 7)).mp
        ((by decide : Nat.Prime 37).dvd_of_dvd_pow h37)
      omega
    · have h37 : 37 ∣ 2801 ^ 2 + 2801 + 1 := by norm_num
      rw [hpv] at h37
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 37) (by decide : Nat.Prime 7)).mp
        ((by decide : Nat.Prime 37).dvd_of_dvd_pow h37)
      omega
  have hp2_ge11 : 11 ≤ p₂ := by
    by_contra hlt
    have hodd2 : p₂ % 2 = 1 := Nat.odd_iff.mp (hp2.odd_of_ne_two (by have := hodd_p p₂ hp2_mem; omega))
    have h5 : p₂ = 5 := by have := hodd_p p₂ hp2_mem; omega
    subst h5
    have hp1_31 : p₁ = 31 := by
      have h31 : p₁ ∣ 31 := by
        have : p₁ ∣ 5 ^ 2 + 5 + 1 := by rw [hpu]; exact dvd_pow_self p₁ (by omega)
        simpa using this
      exact ((Nat.prime_dvd_prime_iff_eq hp1 (by decide : Nat.Prime 31)).mp h31)
    subst hp1_31
    have h11 := hstep1 11 (by decide) (by norm_num)
    have h17351 := hstep1 17351 prime_17351 (by norm_num)
    omega
  have hp3_ge11 : 11 ≤ p₃ := by
    by_contra hlt
    have hodd3 : p₃ % 2 = 1 := Nat.odd_iff.mp (hp3.odd_of_ne_two (by have := hodd_p p₃ hp3_mem; omega))
    have h5 : p₃ = 5 := by have := hodd_p p₃ hp3_mem; omega
    subst h5
    have hp1_31 : p₁ = 31 := by
      have h31 : p₁ ∣ 31 := by
        have : p₁ ∣ 5 ^ 2 + 5 + 1 := by rw [hpv]; exact dvd_pow_self p₁ (by omega)
        simpa using this
      exact ((Nat.prime_dvd_prime_iff_eq hp1 (by decide : Nat.Prime 31)).mp h31)
    subst hp1_31
    have h11 := hstep1 11 (by decide) (by norm_num)
    have h17351 := hstep1 17351 prime_17351 (by norm_num)
    omega
  -- Now Φ_5(p₁) = p₂^a * p₃^b
  let Φ5 := p₁ ^ 4 + p₁ ^ 3 + p₁ ^ 2 + p₁ + 1
  have hΦ5_pos : 0 < Φ5 := by dsimp only [Φ5]; positivity
  have hΦ5_pf : Φ5.primeFactors ⊆ {p₂, p₃} := by
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hstep1 q hq'.1 hq'.2.1
  let a := Φ5.factorization p₂
  let c := Φ5.factorization p₃
  have hΦ5_eq : Φ5 = p₂ ^ a * p₃ ^ c := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : Φ5 ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hsub_prod : ∏ q ∈ Φ5.primeFactors, q ^ Φ5.factorization q =
        ∏ q ∈ ({p₂, p₃} : Finset ℕ), q ^ Φ5.factorization q := by
      refine Finset.prod_subset hΦ5_pf fun q _ hqnot => ?_
      have h0 : Φ5.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hqnot
      rw [h0, pow_zero]
    rw [hsub_prod, Finset.prod_pair h23] at hprod
    exact hprod.symm
  exact weight_eight_gap_aux hp1_ge13 hp2_ge11 hp3_ge11 hu1 hv1 hpu hpv hΦ5_eq

private theorem five_le_total_exponent {b m : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) :
    5 ≤ b.primeFactors.sum b.factorization := by
  have hb0 : b ≠ 0 := by omega
  have hge3 := three_le_card_primeFactors hb hodd hd
  have hpos : ∀ p ∈ b.primeFactors, 1 ≤ b.factorization p := fun p hp =>
    (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hb0 (Nat.mem_primeFactors.mp hp).2.1
  by_contra hlt
  push Not at hlt
  have hcard_le : b.primeFactors.card ≤ b.primeFactors.sum b.factorization := by
    calc b.primeFactors.card = b.primeFactors.sum (fun _ => 1) := by simp
      _ ≤ b.primeFactors.sum b.factorization := Finset.sum_le_sum hpos
  by_cases hsq : ∀ p ∈ b.primeFactors, b.factorization p = 1
  · obtain ⟨h3, h13, h61, h97, h3169⟩ := squarefree_chain_five hb hodd hd hsq
    have hsub : ({3, 13, 61, 97, 3169} : Finset ℕ) ⊆ b.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h5 : 5 ≤ b.primeFactors.card := by
      have hcard5 : ({3, 13, 61, 97, 3169} : Finset ℕ).card = 5 := by decide
      rw [← hcard5]
      exact Finset.card_le_card hsub
    omega
  · push Not at hsq
    rcases hsq with ⟨p₁, hp1_mem, hp1_ne1⟩
    have hp1_ge2 : 2 ≤ b.factorization p₁ := by have := hpos p₁ hp1_mem; omega
    have hcard3 : b.primeFactors.card = 3 := by
      have hsum_split : b.primeFactors.sum b.factorization =
          b.factorization p₁ + (b.primeFactors.erase p₁).sum b.factorization :=
        (Finset.add_sum_erase _ _ hp1_mem).symm
      have herase_le : (b.primeFactors.erase p₁).card ≤
          (b.primeFactors.erase p₁).sum b.factorization := by
        calc (b.primeFactors.erase p₁).card = (b.primeFactors.erase p₁).sum (fun _ => 1) := by simp
          _ ≤ (b.primeFactors.erase p₁).sum b.factorization :=
            Finset.sum_le_sum fun p hp => hpos p (Finset.mem_of_mem_erase hp)
      have hcard_eq : (b.primeFactors.erase p₁).card + 1 = b.primeFactors.card :=
        Finset.card_erase_add_one hp1_mem
      omega
    have herase2 : (b.primeFactors.erase p₁).card = 2 := by
      have := Finset.card_erase_add_one hp1_mem; omega
    rcases Finset.card_eq_two.mp herase2 with ⟨p₂, p₃, h23, herase_eq⟩
    have hS : b.primeFactors = {p₁, p₂, p₃} := by
      rw [← Finset.insert_erase hp1_mem, herase_eq]
    have hp2_mem_e : p₂ ∈ b.primeFactors.erase p₁ := by rw [herase_eq]; simp
    have hp3_mem_e : p₃ ∈ b.primeFactors.erase p₁ := by rw [herase_eq]; simp
    have h12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp2_mem_e).1.symm
    have h13 : p₁ ≠ p₃ := (Finset.mem_erase.mp hp3_mem_e).1.symm
    have hsum_eq : b.primeFactors.sum b.factorization =
        b.factorization p₁ + b.factorization p₂ + b.factorization p₃ := by
      rw [hS, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
    have hp2_ge1 : 1 ≤ b.factorization p₂ := hpos p₂ (Finset.mem_of_mem_erase hp2_mem_e)
    have hp3_ge1 : 1 ≤ b.factorization p₃ := hpos p₃ (Finset.mem_of_mem_erase hp3_mem_e)
    have he1 : b.factorization p₁ = 2 := by omega
    have he2 : b.factorization p₂ = 1 := by omega
    have he3 : b.factorization p₃ = 1 := by omega
    exact weight_eight_211_impossible hb hodd hd hS h12 h13 h23 he1 he2 he3

/-! ## Part 5: Cyclotomic Non-Return (No-Star) & Universal Two-Exception Law -/

/- The arithmetic core `star_val` through `theory_no_star` is contributed by `agent_theoretical`
   (`Theory1612FortyThree/Star.lean`). -/

private theorem star_val {a r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (ha3 : 1 ≤ a) (ha_mod : r ∣ a - 1) :
    ¬ r ^ 2 ∣ ∑ i ∈ range r, a ^ i := by
  let Φ := ∑ i ∈ range r, a ^ i
  change ¬ r ^ 2 ∣ Φ
  obtain ⟨k, hk⟩ := ha_mod
  have ha_eq : a = 1 + r * k := by omega
  have hr2_0 : ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
    rw [← pow_two]
    exact_mod_cast ZMod.natCast_self (r ^ 2)
  have hpow_mod : ∀ i : ℕ,
      ((a : ZMod (r ^ 2)) ^ i) = 1 + (i : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (a : ZMod (r ^ 2)) i, ih, ha_eq]
      push_cast
      linear_combination (i : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) ^ 2 * hr2_0
  have hΦ_mod : (Φ : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    dsimp only [Φ]
    push_cast
    simp_rw [hpow_mod]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum_i : (∑ i ∈ Finset.range r,
        (i : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) * (k : ZMod (r ^ 2))) = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      obtain ⟨m, hm⟩ := hr.odd_of_ne_two (by omega)
      have htri : ∑ i ∈ Finset.range r, i = r * m := by
        have h1 := Finset.sum_range_id_mul_two r
        have hsub : r - 1 = 2 * m := by omega
        rw [hsub] at h1
        have : (∑ i ∈ Finset.range r, i) * 2 = (r * m) * 2 := by
          calc (∑ i ∈ Finset.range r, i) * 2 = r * (2 * m) := h1
            _ = (r * m) * 2 := by ring
        omega
      have hcast : (∑ i ∈ Finset.range r, (i : ZMod (r ^ 2))) =
          (r : ZMod (r ^ 2)) * (m : ZMod (r ^ 2)) := by
        rw [← Nat.cast_sum, htri]
        push_cast
        rfl
      rw [hcast]
      linear_combination (m : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) * hr2_0
    rw [hsum_i, add_zero]
  intro hr2Φ
  have h0 : (Φ : ZMod (r ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Φ (r ^ 2)).mpr hr2Φ
  rw [hΦ_mod] at h0
  have hdvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp h0
  have hle := Nat.le_of_dvd hr.pos hdvd_r
  nlinarith

private theorem star_size (a r : ℕ) (ha : 1 < a) (hr : 2 < r) :
    r < (∑ i ∈ range r, a ^ i) ∧ a < (∑ i ∈ range r, a ^ i) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have h1 : s + 1 < a ^ (s + 1) := Nat.lt_pow_self ha
  have h2 : 0 < a ^ s := Nat.pos_of_ne_zero (pow_ne_zero s (by omega))
  have h3 : a ≤ a^(s+1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ s+1)
  rw [sum_range_succ, sum_range_succ]
  omega

private theorem star_order {q p r : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hr : r.Prime) (hr2 : 2 < r) (hd : p ∣ ∑ i ∈ range r, q ^ i)
    (hne : (∑ i ∈ range r, q ^ i) = p ∨ p ^ 2 ∣ ∑ i ∈ range r, q ^ i) :
    r ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hs : (∑ i ∈ range r, (q : ZMod p)^i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  have hpow : (q : ZMod p)^r = 1 := by
    have h := geom_sum_mul (q : ZMod p) r
    rw [hs, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have h0 : (q : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hr.ne_zero] at hpow
    exact zero_ne_one hpow
  have h1 : (q : ZMod p) ≠ 1 := by
    intro he
    rw [he] at hs
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
    have heq := (Nat.prime_dvd_prime_iff_eq hp hr).mp
      ((ZMod.natCast_eq_zero_iff r p).mp hs)
    subst r
    rcases hne with H|H
    · have hsize := (star_size q p hq.one_lt hr2).1
      omega
    · apply star_val hp hr2 hq.one_le _ H
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub hq.one_le, he]
      simp
  have ho : orderOf (q : ZMod p) = r := by
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · exact (h1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one h0

private theorem star_pow {p : ℕ} (z : ZMod (p^2)) (h : z^2 = 0) (m : ℕ) :
    (1+z)^m = 1 + (m : ZMod (p^2))*z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (1+z) m, ih, Nat.cast_succ]
    linear_combination (m : ZMod (p^2)) * h

private theorem star_prod {a p : ℕ} (ha : 0 < a)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → (q : ZMod (p^2))^(p-1) = 1) :
    (a : ZMod (p^2))^(p-1) = 1 := by
  have hlist : ∀ l : List ℕ, (∀ q ∈ l, (q : ZMod (p^2))^(p-1) = 1) →
      ((l.prod : ℕ) : ZMod (p^2))^(p-1) = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro H
      rw [List.prod_cons, Nat.cast_mul, mul_pow, H x (by simp), one_mul]
      exact ih fun q hq => H q (by simp [hq])
  have ht := hlist a.primeFactorsList (fun q hq =>
    h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rwa [Nat.prod_primeFactorsList ha.ne'] at ht

private theorem star_first {p ℓ : ℕ} (hp : p.Prime) (hl2 : 2 < ℓ) :
    ((∑ i ∈ range ℓ, p ^ i : ℕ) : ZMod (p^2))^(p-1) = 1 - (p : ZMod (p^2)) := by
  have hz : (p : ZMod (p^2))^2 = 0 := by exact_mod_cast ZMod.natCast_self (p^2)
  have he : ((∑ i ∈ range ℓ, p ^ i : ℕ) : ZMod (p^2)) = 1 + (p : ZMod (p^2)) := by
    obtain ⟨s,rfl⟩ : ∃ s, ℓ = s+2 := ⟨ℓ-2, by omega⟩
    push_cast
    rw [sum_range_succ', sum_range_succ']
    have hv (i : ℕ) : (p : ZMod (p^2))^(i+1+1) = 0 := by
      rw [show i+1+1=i+2 by omega, pow_add _ i 2, hz, mul_zero]
    simp_rw [hv]
    simp [add_comm]
  rw [he, star_pow _ hz, Nat.cast_sub hp.one_le, Nat.cast_one]
  linear_combination hz

private theorem star_good {p q r u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hr2 : 2 < r) (hu : 2 ≤ u)
    (he : (∑ i ∈ range r, q ^ i) = p ^ u) :
    (q : ZMod (p^2))^(p-1) = 1 := by
  have hd : p^2 ∣ ∑ i ∈ range r, q ^ i := he.symm ▸ Nat.pow_dvd_pow p hu
  have ho := star_order hq hp hr hr2 (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
    (Or.inr hd)
  have hs : (∑ i ∈ range r, (q : ZMod (p^2))^i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  have hpow : (q : ZMod (p^2))^r = 1 := by
    have h := geom_sum_mul (q : ZMod (p^2)) r
    rw [hs, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  obtain ⟨d,h⟩ := ho
  rw [h, pow_mul _ r d, hpow, one_pow]

private theorem theory_no_star {p ℓ : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range ℓ, p ^ i) ∧
      ∀ r u : ℕ, r.Prime → 2 < r → (∑ i ∈ Finset.range r, q ^ i) ≠ p ^ u := by
  let G := ∑ i ∈ range ℓ, p ^ i
  have hG : 0 < G := lt_trans hℓ.pos (star_size p ℓ hp.one_lt hℓ2).1
  have hbad : ∃ q : ℕ, q.Prime ∧ q ∣ G ∧ (q : ZMod (p^2))^(p-1) ≠ 1 := by
    by_contra! h
    have he := star_prod (p := p) hG h
    rw [show (G : ZMod (p^2))^(p-1) = 1 - p from star_first hp hℓ2] at he
    have hz : (p : ZMod (p^2)) = 0 := by linear_combination -he
    have hh := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p^2)).mp hz)
    nlinarith
  obtain ⟨q,hq,hqG,hqbad⟩ := hbad
  by_contra! hfail
  obtain ⟨r,u,hr,hr2,he⟩ := hfail q hq hqG
  have hsize := star_size q r hq.one_lt hr2
  have hu : u = 1 := by
    by_cases h : 2 ≤ u
    · exact (hqbad (star_good hp hq hr hr2 h he)).elim
    by_cases hu0 : u = 0
    · rw [hu0, pow_zero] at he
      omega
    omega
  rw [hu, pow_one] at he
  have hpq : (p : ZMod q) = 1 := by
    rw [← he]
    obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1, by omega⟩
    push_cast
    rw [sum_range_succ']
    simp
  have hqe : q = ℓ := by
    have ht := (ZMod.natCast_eq_zero_iff G q).mpr hqG
    unfold G at ht
    push_cast at ht
    rw [hpq] at ht
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at ht
    exact (Nat.prime_dvd_prime_iff_eq hq hℓ).mp ((ZMod.natCast_eq_zero_iff ℓ q).mp ht)
  subst q
  have hdiv : ℓ ∣ p-1 := by
    apply (ZMod.natCast_eq_zero_iff _ ℓ).mp
    rw [Nat.cast_sub hp.one_le, hpq]
    simp
  have hnot : ¬ ℓ^2 ∣ G := star_val hℓ hℓ2 hp.one_le hdiv
  obtain ⟨T,hT⟩ := hqG
  have htpos : 0 < T := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hT; omega)
  have hrest : (T : ZMod (p^2))^(p-1) = 1 := by
    apply star_prod htpos
    intro x hx hxt
    have hd : x ∣ G := hT.symm ▸ dvd_mul_of_dvd_right hxt ℓ
    have hne : x ≠ ℓ := by
      rintro rfl
      apply hnot
      rw [hT, pow_two]
      exact Nat.mul_dvd_mul_left x hxt
    obtain ⟨s,w,hs,hs2,hw⟩ := hfail x hx hd
    apply star_good hp hx hs hs2 _ hw
    by_contra! hw2
    have hh := star_size x s hx.one_lt hs2
    have hw1 : w = 1 := by
      by_cases hw0 : w = 0
      · rw [hw0, pow_zero] at hw
        omega
      omega
    rw [hw1, pow_one] at hw
    have hpx : (p : ZMod x) = 1 := by
      rw [← hw]
      obtain ⟨z,rfl⟩ : ∃ z, s=z+1 := ⟨s-1, by omega⟩
      push_cast
      rw [sum_range_succ']
      simp
    have ht := (ZMod.natCast_eq_zero_iff G x).mpr hd
    unfold G at ht
    push_cast at ht
    rw [hpx] at ht
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at ht
    exact hne ((Nat.prime_dvd_prime_iff_eq hx hℓ).mp ((ZMod.natCast_eq_zero_iff ℓ x).mp ht))
  have hpow : (ℓ : ZMod (p^2))^(p-1) = 1 - p := by
    have hx : (G : ZMod (p^2))^(p-1) = 1 - p := star_first hp hℓ2
    rwa [hT, Nat.cast_mul, mul_pow, hrest, mul_one] at hx
  have hrw : (ℓ : ZMod (p^2))^r = 1 + (p : ZMod (p^2))*(ℓ-1) := by
    have h := geom_sum_mul (ℓ : ZMod (p^2)) r
    have hg : (∑ i ∈ range r, (ℓ : ZMod (p^2))^i) = p := by
      have hcast := congrArg (fun x : ℕ => (x : ZMod (p^2))) he
      simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
    rw [hg] at h
    linear_combination -h
  have hz : (p : ZMod (p^2))^2 = 0 := by exact_mod_cast ZMod.natCast_self (p^2)
  have hcmp : (p : ZMod (p^2))*r = (p : ZMod (p^2))*(ℓ-1) := by
    have H : (1 + (p : ZMod (p^2))*(ℓ-1))^(p-1) = (1 + (-(p : ZMod (p^2))))^r := by
      rw [← hrw, ← sub_eq_add_neg, ← hpow, ← pow_mul _ r (p-1), ← pow_mul _ (p-1) r,
        Nat.mul_comm r (p-1)]
    rw [star_pow _ (by rw [mul_pow, hz, zero_mul]), star_pow _ (by simpa using hz),
      Nat.cast_sub hp.one_le, Nat.cast_one] at H
    linear_combination H - ((ℓ : ZMod (p^2))-1)*hz
  have hm : p*r ≡ p*(ℓ-1) [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hℓ.one_le, Nat.cast_one]
    exact hcmp
  rw [pow_two] at hm
  have hrlt : r < p := by omega
  have hllt : ℓ-1 < p := by omega
  have heq := (Nat.ModEq.mul_left_cancel' hp.ne_zero hm).eq_of_lt_of_lt hrlt hllt
  obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hℓ.odd_of_ne_two (by omega)
  omega

private theorem no_star_two_step {b m p ℓ : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) (hp : p ∈ b.primeFactors)
    (hℓ : ℓ.Prime) (hℓd : ℓ ∣ 2 * b.factorization p + 1) :
    ∃ q ∈ b.primeFactors, q ≠ p ∧ q ∣ ∑ i ∈ Finset.range ℓ, p ^ i ∧
      ∀ r : ℕ, r.Prime → r ∣ 2 * b.factorization q + 1 →
        ∃ t ∈ b.primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ ∑ i ∈ Finset.range r, q ^ i := by
  have hb0 : b ≠ 0 := by omega
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp2 : 2 < p := by
    have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have := hpp.two_le; omega
  have hℓ2 : 2 < ℓ := by
    have hne2 : ℓ ≠ 2 := by
      rintro rfl
      omega
    have := hℓ.two_le; omega
  obtain ⟨q, hq, hqΦ, hnostar⟩ := theory_no_star hpp hp2 hℓ hℓ2
  have hΦp : (∑ i ∈ Finset.range ℓ, p ^ i) ∣ σ 1 (p ^ (2 * b.factorization p)) := by
    rw [sigma_one_apply_prime_pow hpp]
    exact geom_sum_dvd_of_dvd p hℓd
  obtain ⟨hqmem, hqne⟩ := prime_dvd_sigma_mem_support hb0 hd hp hq (hqΦ.trans hΦp)
  refine ⟨q, hqmem, hqne, hqΦ, ?_⟩
  intro r hr hrd
  have hr2 : 2 < r := by
    have hne2 : r ≠ 2 := by rintro rfl; omega
    have := hr.two_le; omega
  let N := ∑ i ∈ Finset.range r, q ^ i
  have hN1 : 1 < N := lt_trans (by omega : 1 < r) (star_size q r hq.one_lt hr2).1
  have hNdvd : N ∣ σ 1 (q ^ (2 * b.factorization q)) := by
    rw [sigma_one_apply_prime_pow hq]
    exact geom_sum_dvd_of_dvd q hrd
  by_contra hnone
  push Not at hnone
  have hNpf : N.primeFactors ⊆ {p} := by
    intro t ht
    have ht' := Nat.mem_primeFactors.mp ht
    obtain ⟨htmem, htne⟩ := prime_dvd_sigma_mem_support hb0 hd hqmem ht'.1 (ht'.2.1.trans hNdvd)
    simp only [Finset.mem_singleton]
    by_contra htp
    exact hnone t htmem htp htne ht'.2.1
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have hsub : ∏ t ∈ N.primeFactors, t ^ N.factorization t =
      ∏ t ∈ ({p} : Finset ℕ), t ^ N.factorization t := by
    refine Finset.prod_subset hNpf fun t _ htnot => ?_
    have h0 : N.factorization t = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact htnot
    rw [h0, pow_zero]
  rw [hsub, Finset.prod_singleton] at hprod
  exact hnostar r (N.factorization p) hr hr2 hprod.symm

private theorem two_exceptions_of_not_mem {b m r : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hd : σ 1 (b ^ 2) ∣ (b ^ 2) ^ m) (hr : r.Prime) (hr2 : 2 < r)
    (hrnot : r ∉ b.primeFactors) :
    2 ≤ (b.primeFactors.filter fun p => ¬ r ∣ 2 * b.factorization p + 1).card := by
  have hb0 : b ≠ 0 := by omega
  let E := b.primeFactors.filter fun p => ¬ r ∣ 2 * b.factorization p + 1
  change 2 ≤ E.card
  have hmod_r_exc : ∀ x ∈ b.primeFactors, x % r = 1 → x ∈ E := by
    intro x hx hxm
    by_contra hxnot
    have hrx : r ∣ 2 * b.factorization x + 1 := by
      simp only [E, Finset.mem_filter, not_and, not_not] at hxnot
      exact hxnot hx
    have hx1 : (x : ZMod r) = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod r)) (Nat.div_add_mod x r).symm
      rw [hxm] at h
      push_cast at h
      simpa using h
    have hrΦ : r ∣ ∑ i ∈ Finset.range r, x ^ i := by
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      push_cast
      simp_rw [hx1, one_pow]
      simp
    have hxp : x.Prime := (Nat.mem_primeFactors.mp hx).1
    have hΦx : (∑ i ∈ Finset.range r, x ^ i) ∣ σ 1 (x ^ (2 * b.factorization x)) := by
      rw [sigma_one_apply_prime_pow hxp]
      exact geom_sum_dvd_of_dvd x hrx
    exact hrnot (prime_dvd_sigma_mem_support hb0 hd hx hr (hrΦ.trans hΦx)).1
  have hE1 : 1 ≤ E.card := by
    obtain ⟨q, hqmem⟩ := Nat.nonempty_primeFactors.mpr hb
    by_cases hqE : q ∈ E
    · exact Finset.card_pos.mpr ⟨q, hqE⟩
    · have hrq : r ∣ 2 * b.factorization q + 1 := by
        simp only [E, Finset.mem_filter, not_and, not_not] at hqE
        exact hqE hqmem
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
      have hq2 : 2 < q := by
        have hne2 : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hqmem).2.1)
        have := hqp.two_le; omega
      obtain ⟨p, hp, hpΦ, _, h2r⟩ := zsigmondy_prime_pow hqp hq2 hr hr2 le_rfl
      have hΦq : (∑ i ∈ Finset.range r, (q ^ (r ^ (1 - 1))) ^ i) ∣
          σ 1 (q ^ (2 * b.factorization q)) := by
        rw [sigma_one_apply_prime_pow hqp]
        simpa only [Nat.sub_self, pow_zero, pow_one] using geom_sum_dvd_of_dvd q hrq
      obtain ⟨hpmem, _⟩ := prime_dvd_sigma_mem_support hb0 hd hqmem hp (hpΦ.trans hΦq)
      have hpmod : p % r = 1 := by
        obtain ⟨k, hk⟩ := h2r
        have hsub : p - 1 = r * (2 * k) := by rw [pow_one] at hk; linarith
        have := hp.two_le
        have h1 : p = 1 + r * (2 * k) := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < r)]
      exact Finset.card_pos.mpr ⟨p, hmod_r_exc p hpmem hpmod⟩
  by_contra hlt
  have hEeq1 : E.card = 1 := by omega
  obtain ⟨p, hE⟩ := Finset.card_eq_one.mp hEeq1
  have hpE : p ∈ E := by rw [hE]; simp
  have hpmem : p ∈ b.primeFactors := (Finset.mem_filter.mp hpE).1
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hpmem).1
  have hep : 1 ≤ b.factorization p :=
    hpp.factorization_pos_of_dvd hb0 (Nat.mem_primeFactors.mp hpmem).2.1
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * b.factorization p + 1 ≠ 1)
  obtain ⟨q, hqmem, hqne, _, hnext⟩ := no_star_two_step hb hodd hd hpmem hℓ hℓd
  have hqnotE : q ∉ E := by rw [hE, Finset.mem_singleton]; exact hqne
  have hrq : r ∣ 2 * b.factorization q + 1 := by
    simp only [E, Finset.mem_filter, not_and, not_not] at hqnotE
    exact hqnotE hqmem
  obtain ⟨t, htmem, htp, _, htΦ⟩ := hnext r hr hrq
  have htp' : t.Prime := (Nat.mem_primeFactors.mp htmem).1
  have htr : t ≠ r := fun h => hrnot (h ▸ htmem)
  have htmod : t % r = 1 := by
    have : Fact t.Prime := ⟨htp'⟩
    have hs : ∑ i ∈ Finset.range r, (q : ZMod t) ^ i = 0 := by
      have h := (ZMod.natCast_eq_zero_iff _ t).mpr htΦ
      push_cast at h; exact h
    have hpow : (q : ZMod t) ^ r = 1 := by
      have h := geom_sum_mul (q : ZMod t) r
      rw [hs, zero_mul] at h
      exact sub_eq_zero.mp h.symm
    have hq0 : (q : ZMod t) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hr.ne_zero] at hpow
      exact zero_ne_one hpow
    have hq1 : (q : ZMod t) ≠ 1 := by
      intro h1
      rw [h1] at hs
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
      exact htr ((Nat.prime_dvd_prime_iff_eq htp' hr).mp ((ZMod.natCast_eq_zero_iff r t).mp hs))
    have hord : orderOf (q : ZMod t) = r := by
      rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
      · exact (hq1 (orderOf_eq_one_iff.mp h)).elim
      · exact h
    have hrdiv : r ∣ t - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
    obtain ⟨k, hk⟩ := hrdiv
    have := htp'.two_le
    have h1 : t = 1 + r * k := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < r)]
  have htE : t ∈ E := hmod_r_exc t htmem htmod
  rw [hE, Finset.mem_singleton] at htE
  exact htp htE

/-! ## Residual Hypotheses and Main Reduction -/

def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ k →
    (∀ p ∈ (2 * k + 1).primeFactors, (2 * k + 1).factorization p = 1) →
    3 ∈ (2 * k + 1).primeFactors →
    13 ∈ (2 * k + 1).primeFactors →
    61 ∈ (2 * k + 1).primeFactors →
    97 ∈ (2 * k + 1).primeFactors →
    3169 ∈ (2 * k + 1).primeFactors →
    5 ≤ (2 * k + 1).primeFactors.card →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 →
      q ∈ (2 * k + 1).primeFactors ∧ q ≠ p ∧ jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 → ¬ (q ∣ p ^ 2 + p + 1 ∧ p ∣ q ^ 2 + q + 1)) →
    (∀ p ∈ (2 * k + 1).primeFactors,
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ p ^ 2 + p + 1 ∧
        ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ q ^ 2 + q + 1) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k →
    (∃ p ∈ (2 * k + 1).primeFactors, 2 ≤ (2 * k + 1).factorization p) →
    3 ≤ (2 * k + 1).primeFactors.card →
    5 ≤ (2 * k + 1).primeFactors.sum (2 * k + 1).factorization →
    (∀ p ∈ (2 * k + 1).primeFactors,
      1 + (2 * (2 * k + 1).factorization p + 1).primeFactors.sum
            (2 * (2 * k + 1).factorization p + 1).factorization ≤
        (2 * k + 1).primeFactors.card) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ r j : ℕ, r.Prime → 1 ≤ j →
      r ^ j ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧
        q ∣ ∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i ∧
        orderOf (p : ZMod q) = r ^ j ∧ 2 * r ^ j ∣ q - 1 ∧
        jacobiSym (p : ℤ) q = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ q ∈ (2 * k + 1).primeFactors,
      p ≠ q → p % 4 = 3 → q % 4 = 3 →
      ¬ (q ∣ σ 1 (p ^ (2 * (2 * k + 1).factorization p)) ∧
         p ∣ σ 1 (q ^ (2 * (2 * k + 1).factorization q)))) →
    (∀ p ∈ (2 * k + 1).primeFactors, p % 4 = 3 →
      σ 1 (p ^ (2 * (2 * k + 1).factorization p)) % 4 = 1) →
    (∀ p ∈ (2 * k + 1).primeFactors, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 * (2 * k + 1).factorization p + 1 →
      ∃ q ∈ (2 * k + 1).primeFactors, q ≠ p ∧ q ∣ ∑ i ∈ Finset.range ℓ, p ^ i ∧
        ∀ r : ℕ, r.Prime → r ∣ 2 * (2 * k + 1).factorization q + 1 →
          ∃ t ∈ (2 * k + 1).primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ ∑ i ∈ Finset.range r, q ^ i) →
    (∀ r : ℕ, r.Prime → 2 < r → r ∉ (2 * k + 1).primeFactors →
      2 ≤ ((2 * k + 1).primeFactors.filter fun p => ¬ r ∣ 2 * (2 * k + 1).factorization p + 1).card) →
    ¬ σ 1 ((2 * k + 1) ^ 2) ∣ ((2 * k + 1) ^ 2) ^ m

theorem main : H1 → H2 → OMA.R_mse_3534503_R1.H2 := by
  intro h1 h2 k hk _ m hd
  let b := 2 * k + 1
  have hb : 1 < b := by dsimp only [b]; omega
  have hb0 : b ≠ 0 := by omega
  have hodd : Odd b := ⟨k, rfl⟩
  have hodd_p : ∀ p ∈ b.primeFactors, 2 < p := by
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have := hpp.two_le; omega
  by_cases hsq : ∀ p ∈ b.primeFactors, b.factorization p = 1
  · obtain ⟨hc3, hc13, hc61, hc97, hc3169⟩ := squarefree_chain_five hb hodd hd hsq
    have hcard5 : 5 ≤ b.primeFactors.card := by
      have hsub : ({3, 13, 61, 97, 3169} : Finset ℕ) ⊆ b.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hc : ({3, 13, 61, 97, 3169} : Finset ℕ).card = 5 := by decide
      rw [← hc]
      exact Finset.card_le_card hsub
    have hclosed : ∀ p ∈ b.primeFactors, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 →
        q ∈ b.primeFactors ∧ q ≠ p ∧ jacobiSym (p : ℤ) q = 1 := by
      intro p hp q hq hqd
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hsig : σ 1 (p ^ (2 * b.factorization p)) = p ^ 2 + p + 1 := by
        rw [hsq p hp, mul_one, sigma_one_apply_prime_pow hpp]
        simp [Finset.sum_range_succ]; ring
      obtain ⟨hqmem, hqne⟩ := prime_dvd_sigma_mem_support hb0 hd hp hq (hsig ▸ hqd)
      exact ⟨hqmem, hqne, jacobi_eq_one_of_dvd_sigma hpp hq (hsig ▸ hqd)⟩
    have hqr : ∀ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors,
        p ≠ q → p % 4 = 3 → q % 4 = 3 → ¬ (q ∣ p ^ 2 + p + 1 ∧ p ∣ q ^ 2 + q + 1) := by
      intro p hp q hq _ hp3 hq3 ⟨hpq, hqp⟩
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hqq := (Nat.mem_primeFactors.mp hq).1
      have hsp : σ 1 (p ^ (2 * b.factorization p)) = p ^ 2 + p + 1 := by
        rw [hsq p hp, mul_one, sigma_one_apply_prime_pow hpp]
        simp [Finset.sum_range_succ]; ring
      have hsq' : σ 1 (q ^ (2 * b.factorization q)) = q ^ 2 + q + 1 := by
        rw [hsq q hq, mul_one, sigma_one_apply_prime_pow hqq]
        simp [Finset.sum_range_succ]; ring
      exact no_mutual_edge_three_mod_four hpp hqq hp3 hq3 (hsp ▸ hpq) (hsq' ▸ hqp)
    have hstep2 : ∀ p ∈ b.primeFactors,
        ∃ q ∈ b.primeFactors, q ≠ p ∧ q ∣ p ^ 2 + p + 1 ∧
          ∃ t ∈ b.primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ q ^ 2 + q + 1 := by
      intro p hp
      have h3p : 3 ∣ 2 * b.factorization p + 1 := by rw [hsq p hp]
      obtain ⟨q, hqmem, hqne, hqΦ, hnext⟩ :=
        no_star_two_step hb hodd hd hp (by decide : Nat.Prime 3) h3p
      have h3q : 3 ∣ 2 * b.factorization q + 1 := by rw [hsq q hqmem]
      obtain ⟨t, htmem, htp, htq, htΦ⟩ := hnext 3 (by decide : Nat.Prime 3) h3q
      have hpcalc : ∑ i ∈ Finset.range 3, p ^ i = p ^ 2 + p + 1 := by
        simp [Finset.sum_range_succ]; ring
      have hqcalc : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
        simp [Finset.sum_range_succ]; ring
      exact ⟨q, hqmem, hqne, hpcalc ▸ hqΦ, t, htmem, htp, htq, hqcalc ▸ htΦ⟩
    exact h1 k m hk hsq hc3 hc13 hc61 hc97 hc3169 hcard5 hclosed hqr hstep2 hd
  · have hnsq : ∃ p ∈ b.primeFactors, 2 ≤ b.factorization p := by
      push Not at hsq
      rcases hsq with ⟨p, hp, hne1⟩
      have hpos := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hb0
        (Nat.mem_primeFactors.mp hp).2.1
      exact ⟨p, hp, by omega⟩
    have hcard3 := three_le_card_primeFactors hb hodd hd
    have htot5 := five_le_total_exponent hb hodd hd
    have hOm : ∀ p ∈ b.primeFactors,
        1 + (2 * b.factorization p + 1).primeFactors.sum (2 * b.factorization p + 1).factorization ≤
          b.primeFactors.card := fun p hp => card_ge_one_add_Omega hb hodd hd hp
    have hzsig : ∀ p ∈ b.primeFactors, ∀ r j : ℕ, r.Prime → 1 ≤ j →
        r ^ j ∣ 2 * b.factorization p + 1 →
        ∃ q ∈ b.primeFactors, q ≠ p ∧
          q ∣ ∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i ∧
          orderOf (p : ZMod q) = r ^ j ∧ 2 * r ^ j ∣ q - 1 ∧
          jacobiSym (p : ℤ) q = 1 := by
      intro p hp r j hr hj hrj
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hr2 : 2 < r := by
        have hne2 : r ≠ 2 := by
          rintro rfl
          have h2d : 2 ∣ 2 * b.factorization p + 1 :=
            (dvd_pow_self 2 (by omega : j ≠ 0)).trans hrj
          omega
        have := hr.two_le; omega
      obtain ⟨q, hq, hqΦ, hord, h2rj⟩ := zsigmondy_prime_pow hpp (hodd_p p hp) hr hr2 hj
      have hΦ_dvd_sig : (∑ i ∈ Finset.range r, (p ^ (r ^ (j - 1))) ^ i) ∣
          σ 1 (p ^ (2 * b.factorization p)) := by
        rw [sigma_one_apply_prime_pow hpp]
        have h1 := geom_sum_block_dvd p r (r ^ (j - 1))
        have hexp : r ^ (j - 1) * r = r ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj]
        rw [hexp] at h1
        exact h1.trans (geom_sum_dvd_of_dvd p hrj)
      obtain ⟨hqmem, hqne⟩ := prime_dvd_sigma_mem_support hb0 hd hp hq (hqΦ.trans hΦ_dvd_sig)
      have hleg := jacobi_eq_one_of_dvd_sigma hpp hq (hqΦ.trans hΦ_dvd_sig)
      exact ⟨q, hqmem, hqne, hqΦ, hord, h2rj, hleg⟩
    have hqr : ∀ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors,
        p ≠ q → p % 4 = 3 → q % 4 = 3 →
        ¬ (q ∣ σ 1 (p ^ (2 * b.factorization p)) ∧ p ∣ σ 1 (q ^ (2 * b.factorization q))) := by
      intro p hp q hq _ hp3 hq3 ⟨hpq, hqp⟩
      exact no_mutual_edge_three_mod_four (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1 hp3 hq3 hpq hqp
    have hmod4 : ∀ p ∈ b.primeFactors, p % 4 = 3 →
        σ 1 (p ^ (2 * b.factorization p)) % 4 = 1 := fun p hp hp3 =>
      sigma_mod_four_of_three_mod_four (Nat.mem_primeFactors.mp hp).1 hp3
    have hnostar : ∀ p ∈ b.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 2 * b.factorization p + 1 →
        ∃ q ∈ b.primeFactors, q ≠ p ∧ q ∣ ∑ i ∈ Finset.range ℓ, p ^ i ∧
          ∀ r : ℕ, r.Prime → r ∣ 2 * b.factorization q + 1 →
            ∃ t ∈ b.primeFactors, t ≠ p ∧ t ≠ q ∧ t ∣ ∑ i ∈ Finset.range r, q ^ i :=
      fun p hp ℓ hℓ hℓd => no_star_two_step hb hodd hd hp hℓ hℓd
    have hexc : ∀ r : ℕ, r.Prime → 2 < r → r ∉ b.primeFactors →
        2 ≤ (b.primeFactors.filter fun p => ¬ r ∣ 2 * b.factorization p + 1).card :=
      fun r hr hr2 hrnot => two_exceptions_of_not_mem hb hodd hd hr hr2 hrnot
    exact h2 k m hk hnsq hcard3 htot5 hOm hzsig hqr hmod4 hnostar hexc hd

end OMA.R_mse_3534503_R1_H2_R1
