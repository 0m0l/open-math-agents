import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R19
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R19.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R19.H1

/-!
# Structural and Modular Elimination for Splitting-Weight Equality (`W (2^a + 1) = a + 1`)

Target `OMA.R_Erdos1052_erdos_1052_R2_H2_R19.H1` reduces odd powerful cores with exact splitting-weight
balance `A c = B c`, forcing `W (2 ^ a + 1) = a + 1` and `2 ^ W d < 2 * d` for every `d ∣ 2 ^ a + 1`.

We prove unconditionally:
1. Odd multiples of `3` (`9 ≤ a`, `3 ∣ a`), all odd exponents with at least two distinct prime
   factors, all `25 ∣ a`, and Wagstaff primes at `a % 6 = 5` are impossible (`H1` leaves only
   odd prime powers `p ^ k` with `7 ≤ p` and `p ∉ {11, 13, 17, 19, 23, 29, 41, 47}`).
2. Ratio-floor bounds `2 ^ m * 2 ^ W d < (2 ^ m + 1) * d` for odd-quotient divisors eliminate all
   low-2-adic witnesses across `v_2(a) ∈ {1, 2, 3}` (`H2`).
3. Explicit Fermat witness elimination for `v_2(a) ∈ {4, 5, 6, 9, 10, 11, 12}` pushes all remaining
   even exponents to `7 ≤ v_2(a)`, together with Fermat-prime rigidity (`r` odd prime and
   `2 ^ r - 1` a prime power `p ^ k` with `7 ≤ p`) (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R19_H1_R1

open Finset

/-- Residual odd prime-power exponents `a = p ^ k` (`9 ≤ a`, `7 ≤ p`, `p ∉ {11..47}`),
together with exact unique `3 (mod 8)` factor structure of `(2 ^ a + 1) / 3`. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | 9 ≤ a ∧ Odd a ∧ W (2 ^ a + 1) = a + 1 ∧
        (∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ a = p ^ k ∧
          p ∉ ({11, 13, 17, 19, 23, 29, 41, 47} : Finset ℕ)) ∧
        (∀ d : ℕ, d ∣ (2 ^ a + 1) / 3 → 2 * 2 ^ W d < 3 * d) ∧
        (∃! q : ℕ, q.Prime ∧ q % 8 = 3 ∧ q ∣ (2 ^ a + 1) / 3) ∧
        (∀ q : ℕ, q.Prime → q % 8 = 3 → ¬ q ^ 2 ∣ (2 ^ a + 1) / 3) ∧
        (∀ q : ℕ, q.Prime → q ∣ (2 ^ a + 1) / 3 → q % 8 = 1 ∨ q % 8 = 3) ∧
        (a % 6 = 5 → ¬ ((2 ^ a + 1) / 3).Prime) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Residual low-2-adic even exponents `a = 2 ^ r * u` with `r ∈ {1, 2, 3}` and `Odd u`,
avoiding all eliminated small odd divisors `u`. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 1 ∧
        (∃ r u : ℕ, r ∈ ({1, 2, 3} : Finset ℕ) ∧ Odd u ∧ 3 ≤ u ∧ a = 2 ^ r * u ∧
          (∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ (2 ^ r) + 1) →
            2 ^ (2 ^ r) * 2 ^ W d < (2 ^ (2 ^ r) + 1) * d) ∧
          (r = 1 → ∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ u) ∧
          (r = 2 → ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 11 ∣ u) ∧
          (r = 3 → ¬ 3 ∣ u ∧ ¬ 7 ∣ u)) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Residual high-2-adic even exponents `a = 2 ^ r * u` with `7 ≤ r`, `r ∉ {9, 10, 11, 12}`,
`Odd u`, and prime-index Fermat rigidity. -/
def H3 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 1 ∧
        (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 * d) ∧
        (∃ r u : ℕ, 7 ≤ r ∧ r ∉ ({9, 10, 11, 12} : Finset ℕ) ∧ Odd u ∧ a = 2 ^ r * u ∧
          ((2 ^ (2 ^ r) + 1).Prime → r.Prime ∧ Odd r ∧
            ∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ 2 ^ r - 1 = p ^ k)) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

section PrimalityAndModular

private def modPow (p a n : ℕ) : ℕ :=
  n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1

private lemma modPow_cast (p a n : ℕ) : ((modPow p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  unfold modPow
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma prime_of_lucas (p a : ℕ) (factors : List ℕ) (hp_lt : 1 < p)
    (hf : factors.prod = p - 1) (hp : ∀ q ∈ factors, q.Prime)
    (h1 : modPow p a (p - 1) = 1)
    (h2 : factors.all (fun q => decide (modPow p a ((p - 1) / q) ≠ 1 ∧ modPow p a ((p - 1) / q) < p)) = true) :
    p.Prime := by
  have : Fact (1 < p) := ⟨hp_lt⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_cast, h1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hqprop := of_decide_eq_true (List.all_eq_true.mp h2 q hmem)
    intro heq
    rw [← modPow_cast] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hqprop.2, ZMod.val_one] at hval
    exact hqprop.1 hval

private def sqMod (p a : ℕ) : ℕ → ℕ
  | 0 => a % p
  | r + 1 => let x := sqMod p a r; (x * x) % p

private lemma sqMod_cast (p a r : ℕ) : ((sqMod p a r : ℕ) : ZMod p) = (a : ZMod p) ^ (2 ^ r) := by
  induction r with
  | zero => simp [sqMod]
  | succ r ih =>
    simp only [sqMod, ZMod.natCast_mod, Nat.cast_mul, ih]
    rw [← pow_add, ← two_mul, ← pow_succ']

private lemma modPow_dvd_two_pow_add_one {p m : ℕ} (hp : 1 < p) (hm : modPow p 2 m = p - 1) :
    p ∣ 2 ^ m + 1 := by
  have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := modPow_cast p 2 m
    rw [hm] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

private lemma sqMod_dvd_two_pow_add_one {p r : ℕ} (hp : 1 < p) (hr : sqMod p 2 r = p - 1) :
    p ∣ 2 ^ (2 ^ r) + 1 := by
  have hcast : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := sqMod_cast p 2 r
    rw [hr] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

end PrimalityAndModular

section GeneralTheory

private lemma weight_two_pow_add_one_eq (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    (c a : ℕ) (hc : Odd c) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) =
      (∑ p ∈ c.primeFactors, c.factorization p * W p))
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    W (2 ^ a + 1) = a + 1 := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2mem : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.insert_eq]
  have hfac : ∀ q, (2 ^ a * c).factorization q = (2 ^ a).factorization q + c.factorization q :=
    fun q => by rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hfacq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2mem (h ▸ hq)
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2mem, hfac2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfacq q hq]
  rw [hu] at heq
  have hcore0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hS1 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hS2 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hseed0 : 1 + 2 ^ a ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  have hw := congrArg W heq
  rw [hadd _ _ (mul_ne_zero hseed0 hcore0) hS1, hadd _ _ hseed0 hcore0,
    hadd _ _ (mul_ne_zero two_ne_zero hb0) hS2, hadd _ _ two_ne_zero hb0,
    hadd _ _ h2a hc0, hW2, OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd 2 two_ne_zero,
    hW2, mul_one] at hw
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd c.primeFactors _ (fun q _ => by omega),
    OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd S _ (fun p _ => by omega),
    OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd S _ (fun p hp => (hS p hp).1.ne_zero)] at hw
  have hsimple : ∑ p ∈ S, W (1 + p) = ∑ p ∈ S, W p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := fun h => (hS p hp).2 (h ▸ Dvd.dvd.mul_right (dvd_pow_self 2 ha) c)
    rw [add_comm, hshift p (hS p hp).1 hp2]
  have hWc : W c = ∑ p ∈ c.primeFactors, c.factorization p * W p := by
    have hself : ∏ q ∈ c.primeFactors, q ^ c.factorization q = c := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hc0]
      rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [← hself]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd c.primeFactors _
      (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    exact Finset.sum_congr rfl fun q hq =>
      OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd q (Nat.prime_of_mem_primeFactors hq).ne_zero _
  rw [hsimple, hWc, hbal, add_comm 1 (2 ^ a)] at hw
  omega

private lemma two_pow_weight_lt_two_mul_of_dvd (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a d : ℕ} (ha : W (2 ^ a + 1) = a + 1) (hd : d ∣ 2 ^ a + 1) :
    2 ^ W d < 2 * d := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact Nat.succ_ne_zero _ hk
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hk
    exact Nat.succ_ne_zero _ hk
  have hw := congrArg W hk
  rw [ha, hadd d k hd0 hk0] at hw
  have hk_le : k ≤ 2 ^ W k := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift k hk0
  have h1 : 2 ^ W d * k ≤ 2 ^ (W d + W k) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hk_le
  have h2 : 2 ^ (W d + W k) = 2 * 2 ^ a := by rw [← hw, pow_succ']
  have h3 : 2 * 2 ^ a < 2 * (d * k) := by rw [← hk]; omega
  have h4 : 2 ^ W d * k < (2 * d) * k := by
    calc 2 ^ W d * k ≤ 2 * 2 ^ a := h1.trans_eq h2
      _ < 2 * (d * k) := h3
      _ = (2 * d) * k := by ring
  exact Nat.lt_of_mul_lt_mul_right h4

private lemma ratio_floor_of_dvd_quot (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {m a d : ℕ} (hm_div : m ∣ a) (hodd : Odd (a / m))
    (hwm : W (2 ^ m + 1) = m + 1) (hwa : W (2 ^ a + 1) = a + 1)
    (hd : d ∣ (2 ^ a + 1) / (2 ^ m + 1)) :
    2 ^ m * 2 ^ W d < (2 ^ m + 1) * d := by
  obtain ⟨t, ht⟩ := hm_div
  have htm : a / m = t := by
    by_cases hm0 : m = 0
    · simp [hm0] at ht; subst ht; simp at hodd
    · rw [ht]; exact Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hm0)
  rw [htm] at hodd
  have hdvd_base : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ m) 1
  obtain ⟨Q, hQ⟩ := hdvd_base
  have hQeq : (2 ^ a + 1) / (2 ^ m + 1) = Q := by
    rw [hQ, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hQeq] at hd
  obtain ⟨k, hk⟩ := hd
  have hfull : 2 ^ a + 1 = ((2 ^ m + 1) * d) * k := by rw [hQ, hk]; ring
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hfull; exact Nat.succ_ne_zero _ hfull
  have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hfull; exact Nat.succ_ne_zero _ hfull
  have hq0 : 2 ^ m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hw := congrArg W hfull
  rw [hwa, hadd _ _ (mul_ne_zero hq0 hd0) hk0, hadd _ _ hq0 hd0, hwm] at hw
  have ha_eq : a = m + W d + W k := by omega
  have hk_le : k ≤ 2 ^ W k := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift k hk0
  have h1 : (2 ^ m * 2 ^ W d) * k ≤ 2 ^ a := by
    calc (2 ^ m * 2 ^ W d) * k ≤ (2 ^ m * 2 ^ W d) * 2 ^ W k := Nat.mul_le_mul_left _ hk_le
      _ = 2 ^ (m + W d + W k) := by simp only [pow_add]
      _ = 2 ^ a := by rw [ha_eq]
  have h2 : (2 ^ m * 2 ^ W d) * k < ((2 ^ m + 1) * d) * k := by
    calc (2 ^ m * 2 ^ W d) * k ≤ 2 ^ a := h1
      _ < 2 ^ a + 1 := Nat.lt_succ_self _
      _ = ((2 ^ m + 1) * d) * k := hfull
  exact Nat.lt_of_mul_lt_mul_right h2

private lemma prime_mod3_ne1_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q = 3 ∨ q % 3 = 2) :
    4 * q ≤ 3 * 2 ^ W q := by
  rcases hqm with rfl | hq2mod3
  · have hW3 : W 3 = 2 := by
      rw [hshift 3 (by decide) (by decide)]
      change W (2 * 2) = 2
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    rw [hW3]; norm_num
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have h2 : 2 ∣ q + 1 := hq_odd.add_one.two_dvd
    have h3 : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h6 : 6 ∣ q + 1 := by
      have hc : Nat.Coprime 2 3 := by decide
      exact hc.mul_dvd_of_dvd_of_dvd h2 h3
    obtain ⟨t, ht⟩ := h6
    have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
    have hWt : t ≤ 2 ^ W t := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift t ht0
    have hW6 : W 6 = 3 := by
      change W (2 * 3) = 3
      rw [hadd 2 3 two_ne_zero (by decide), hW2, hshift 3 (by decide) (by decide)]
      change 1 + W (2 * 2) = 3
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    have hWq : W q = 3 + W t := by
      rw [hshift q hq hq2, ht, hadd 6 t (by decide) ht0, hW6]
    rw [hWq, pow_add]
    have ht_mul : 4 * (6 * t) ≤ 3 * (2 ^ 3 * 2 ^ W t) := by
      have : 24 * t ≤ 24 * 2 ^ W t := Nat.mul_le_mul_left 24 hWt
      linarith
    omega

private lemma exists_prime_mod3_ne1_of_mod3_ne1 :
    ∀ t : ℕ, 1 ≤ t → Odd t → t % 3 ≠ 1 → ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ (r = 3 ∨ r % 3 = 2) ∧ r ∣ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht1 ht_odd htmod
    have ht_gt1 : 1 < t := by omega
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd ht_gt1.ne'
    have hr2 : r ≠ 2 := by
      intro h
      rw [h] at hrd
      exact ht_odd.not_two_dvd_nat hrd
    by_cases hrm : r = 3 ∨ r % 3 = 2
    · exact ⟨r, hrp, hr2, hrm, hrd⟩
    · have hr1 : r % 3 = 1 := by
        have : r % 3 ≠ 0 := fun h0 => hrm (Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide) hrp).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
        omega
      obtain ⟨k, hk⟩ := hrd
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk_lt : k < t := by
        rw [hk]
        exact lt_mul_of_one_lt_left (by omega) hrp.one_lt
      have hk_odd : Odd k := by
        rcases Nat.even_or_odd k with hev | hod
        · exfalso
          have : Even t := by rw [hk]; exact hev.mul_left r
          exact (Nat.not_even_iff_odd.mpr ht_odd) this
        · exact hod
      have hk_mod : k % 3 ≠ 1 := by
        intro hk1m
        apply htmod
        rw [hk, Nat.mul_mod, hr1, hk1m]
      obtain ⟨r', hr'p, hr'2, hr'm, hr'd⟩ := ih k hk_lt hk1 hk_odd hk_mod
      exact ⟨r', hr'p, hr'2, hr'm, hr'd.trans ⟨r, by rw [hk, mul_comm]⟩⟩

private lemma prime_mod8_eq3_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    4 * p ≤ 3 * 2 ^ W p := by
  by_cases hp3 : p = 3
  · exact prime_mod3_ne1_weight_bound W hadd hW2 hshift hp (by omega) (Or.inl hp3)
  · have hp2 : p ≠ 2 := by omega
    have h4 : 4 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := h4
    have ht1 : 1 ≤ t := by omega
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | hod
      · exfalso; omega
      · exact hod
    have ht_mod3 : t % 3 ≠ 1 := by
      intro h1
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3p).symm
    obtain ⟨r, hrp, hr2, hrm, hrd⟩ := exists_prime_mod3_ne1_of_mod3_ne1 t ht1 ht_odd ht_mod3
    obtain ⟨m, hm⟩ := hrd
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
    have hrb := prime_mod3_ne1_weight_bound W hadd hW2 hshift hrp hr2 hrm
    have hmb := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift m hm0
    have hWt : 4 * t ≤ 3 * 2 ^ W t := by
      rw [hm, hadd r m hrp.ne_zero hm0, pow_add]
      calc 4 * (r * m) = (4 * r) * m := by ring
        _ ≤ (3 * 2 ^ W r) * 2 ^ W m := Nat.mul_le_mul hrb hmb
        _ = 3 * (2 ^ W r * 2 ^ W m) := by ring
    have hW4 : W 4 = 2 := by
      change W (2 * 2) = 2
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    have hWp : W p = 2 + W t := by
      rw [hshift p hp hp2, ht, hadd 4 t (by decide) (by omega), hW4]
    rw [hWp, pow_add]
    calc 4 * p ≤ 4 * (p + 1) := by omega
      _ = 4 * (4 * t) := by rw [ht]
      _ ≤ 4 * (3 * 2 ^ W t) := Nat.mul_le_mul_left 4 hWt
      _ = 3 * (2 ^ 2 * 2 ^ W t) := by ring

private lemma prime_dvd_two_pow_odd_add_one_mod8 {u p : ℕ} (hu : Odd u)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ u + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hdvd
    have hmod : (2 ^ u + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : 1 ≤ u := hu.pos
    rw [show u = (u - 1) + 1 by omega, pow_succ] at hmod
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hu
  have hz : (2 : ZMod p) ^ (2 * k + 1) = -1 := by
    have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    calc -2 = 2 * (-1 : ZMod p) := by ring
      _ = 2 * (2 : ZMod p) ^ (2 * k + 1) := by rw [hz]
      _ = (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        ring
  exact (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsq

private lemma exists_prime_mod8_eq3_of_mod8_eq3 :
    ∀ M : ℕ, 1 ≤ M → M % 8 = 3 →
      (∀ p : ℕ, p.Prime → p ∣ M → p % 8 = 1 ∨ p % 8 = 3) →
      ∃ q : ℕ, q.Prime ∧ q % 8 = 3 ∧ q ∣ M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM1 hM8 hall
    have hMgt : 1 < M := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hMgt.ne'
    rcases hall p hp hpd with hp1 | hp3
    · obtain ⟨k, hk⟩ := hpd
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk_lt : k < M := by
        rw [hk]
        exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hk8 : k % 8 = 3 := by
        have : M % 8 = (p * k) % 8 := by rw [hk]
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at this
        omega
      obtain ⟨q, hqp, hq3, hqd⟩ := ih k hk_lt hk1 hk8 fun r hr hrd =>
        hall r hr (hrd.trans ⟨p, by rw [hk, mul_comm]⟩)
      exact ⟨q, hqp, hq3, hqd.trans ⟨p, by rw [hk, mul_comm]⟩⟩
    · exact ⟨p, hp, hp3, hpd⟩

private lemma odd_two_mod8_eq3_factors_impossible (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a q1 q2 : ℕ} (hwa : W (2 ^ a + 1) = a + 1)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_8 : q1 % 8 = 3) (hq2_8 : q2 % 8 = 3)
    (hd : q1 * q2 ∣ (2 ^ a + 1) / 3) (h3 : 3 ∣ 2 ^ a + 1) :
    False := by
  have hd_full : (3 * (q1 * q2)) ∣ 2 ^ a + 1 := by
    obtain ⟨Q, hQ⟩ := h3
    obtain ⟨R, hR⟩ := hd
    have hQeq : (2 ^ a + 1) / 3 = Q := by rw [hQ, Nat.mul_div_cancel_left _ (by decide)]
    rw [hQeq] at hR
    exact ⟨R, by rw [hQ, hR]; ring⟩
  obtain ⟨R, hR⟩ := hd_full
  have hR0 : R ≠ 0 := by intro h; rw [h, mul_zero] at hR; exact Nat.succ_ne_zero _ hR
  have hq1_0 : q1 ≠ 0 := hq1.ne_zero
  have hq2_0 : q2 ≠ 0 := hq2.ne_zero
  have hW3 : W 3 = 2 := by
    rw [hshift 3 (by decide) (by decide)]
    change W (2 * 2) = 2
    rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
  have hw := congrArg W hR
  rw [hwa, hadd _ R (by positivity) hR0, hadd 3 (q1 * q2) (by decide) (mul_ne_zero hq1_0 hq2_0),
    hadd q1 q2 hq1_0 hq2_0, hW3] at hw
  have h1 := prime_mod8_eq3_weight_bound W hadd hW2 hshift hq1 hq1_8
  have h2 := prime_mod8_eq3_weight_bound W hadd hW2 hshift hq2 hq2_8
  have hR_le : R ≤ 2 ^ W R := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift R hR0
  have hsum : W q1 + W q2 + W R + 1 = a := by omega
  have hmul : 16 * (q1 * q2 * R) ≤ 9 * (2 ^ W q1 * 2 ^ W q2 * 2 ^ W R) := by
    calc 16 * (q1 * q2 * R) = (4 * q1) * (4 * q2) * R := by ring
      _ ≤ (3 * 2 ^ W q1) * (3 * 2 ^ W q2) * 2 ^ W R :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hR_le
      _ = 9 * (2 ^ W q1 * 2 ^ W q2 * 2 ^ W R) := by ring
  have hpow : 2 * (2 ^ W q1 * 2 ^ W q2 * 2 ^ W R) = 2 ^ a := by
    rw [← pow_add, ← pow_add, ← pow_succ', hsum]
  have hleft : 32 * (2 ^ a + 1) = 2 * 3 * (16 * (q1 * q2 * R)) := by rw [hR]; ring
  have hright : 2 * 3 * (9 * (2 ^ W q1 * 2 ^ W q2 * 2 ^ W R)) = 27 * 2 ^ a := by
    rw [← hpow]; ring
  have hfinal : 32 * (2 ^ a + 1) ≤ 27 * 2 ^ a := by
    rw [hleft, ← hright]
    exact Nat.mul_le_mul_left 6 hmul
  omega

private lemma three_dvd_two_pow_odd_add_one {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  have hmod : 2 ^ n % 3 = 2 := by
    obtain ⟨k, rfl⟩ := hn
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem odd_three_dvd_impossible (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (h3a : 3 ∣ a) (hwa : W (2 ^ a + 1) = a + 1) :
    False := by
  obtain ⟨u, hu_eq⟩ := h3a
  have hu3 : 3 ≤ u := by omega
  have hu_odd : Odd u := by
    rcases Nat.even_or_odd u with hev | hod
    · exfalso; have : Even a := by rw [hu_eq]; exact hev.mul_left 3
      exact (Nat.not_even_iff_odd.mpr ha_odd) this
    · exact hod
  have h3_dvd_2u1 : 3 ∣ 2 ^ u + 1 := three_dvd_two_pow_odd_add_one hu_odd
  obtain ⟨M, hM⟩ := h3_dvd_2u1
  have h3_cubic : (2 ^ u) ^ 3 + 1 = (2 ^ u + 1) * (2 ^ (2 * u) + 1 - 2 ^ u) := by
    have hle : 2 ^ u ≤ 2 ^ (2 * u) + 1 :=
      (pow_le_pow_right₀ (by decide) (by omega : u ≤ 2 * u)).trans (Nat.le_succ _)
    zify [hle]
    have hsq : (2 : ℤ) ^ (2 * u) = ((2 : ℤ) ^ u) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsq]
    ring
  have ha_pow : 2 ^ a + 1 = (2 ^ u) ^ 3 + 1 := by rw [hu_eq, mul_comm 3 u, pow_mul]
  have hK_mod3 : 3 ∣ 2 ^ (2 * u) + 1 - 2 ^ u := by
    have hle : 2 ^ u ≤ 2 ^ (2 * u) := pow_le_pow_right₀ (by decide) (by omega)
    apply Nat.dvd_of_mod_eq_zero
    have h22u : 2 ^ (2 * u) % 3 = 1 := by rw [pow_mul]; norm_num [Nat.pow_mod]
    omega
  obtain ⟨K, hK⟩ := hK_mod3
  have h9_fac : 2 ^ a + 1 = 3 * (3 * M * K) := by
    rw [ha_pow, h3_cubic, hM, hK]; ring
  have h3_2a1 : 3 ∣ 2 ^ a + 1 := ⟨3 * M * K, h9_fac⟩
  have hquot : (2 ^ a + 1) / 3 = 3 * M * K := by
    rw [h9_fac, Nat.mul_div_cancel_left _ (by decide)]
  have h8_2u : 8 ∣ 2 ^ u := by
    obtain ⟨s, hs⟩ : ∃ s, u = s + 3 := ⟨u - 3, by omega⟩
    rw [hs, pow_add]
    exact dvd_mul_left 8 (2 ^ s)
  have hM1 : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    omega
  have hM8 : M % 8 = 3 := by
    obtain ⟨t, ht⟩ := h8_2u
    have : (3 * M) % 8 = 1 := by rw [← hM, ht]; omega
    omega
  by_cases h3M : 3 ∣ M
  · obtain ⟨M', hM'⟩ := h3M
    have hd : 3 * 3 ∣ (2 ^ a + 1) / 3 := ⟨M' * K, by rw [hquot, hM']; ring⟩
    exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa (by decide) (by decide)
      (by decide) (by decide) hd h3_2a1
  · have hall : ∀ p : ℕ, p.Prime → p ∣ M → p % 8 = 1 ∨ p % 8 = 3 := by
      intro p hp hpd
      exact prime_dvd_two_pow_odd_add_one_mod8 hu_odd hp (hpd.trans ⟨3, by rw [hM, mul_comm]⟩)
    obtain ⟨q, hqp, hq8, hqd⟩ := exists_prime_mod8_eq3_of_mod8_eq3 M hM1 hM8 hall
    obtain ⟨M', hM'⟩ := hqd
    have hd : 3 * q ∣ (2 ^ a + 1) / 3 := ⟨M' * K, by rw [hquot, hM']; ring⟩
    exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa (by decide) hqp
      (by decide) hq8 hd h3_2a1

private lemma odd_prime_dvd_div3_mod8_eq3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ (2 ^ p + 1) / 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2p_mod3 : 2 ^ p % 3 = 2 := by
    obtain ⟨k, rfl⟩ := hp_odd
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h3_dvd : 3 ∣ 2 ^ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨M, hM⟩ := h3_dvd
  have hMeq : (2 ^ p + 1) / 3 = M := by rw [hM, Nat.mul_div_cancel_left _ (by decide)]
  rw [hMeq]
  have hM1 : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    exact Nat.succ_ne_zero _ hM
  have h8_2p : 8 ∣ 2 ^ p := by
    obtain ⟨s, hs⟩ : ∃ s, p = s + 3 := ⟨p - 3, by omega⟩
    rw [hs, pow_add]
    exact dvd_mul_left 8 (2 ^ s)
  have hM8 : M % 8 = 3 := by
    obtain ⟨t, ht⟩ := h8_2p
    have : (3 * M) % 8 = 1 := by rw [← hM, ht]; omega
    omega
  have hnot3 : ¬ 3 ∣ M := by
    intro h3M
    have h9 : 9 ∣ 2 ^ p + 1 := by
      obtain ⟨m, hm⟩ := h3M
      exact ⟨m, by rw [hM, hm]; ring⟩
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hm9 : (2 ^ p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
    have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      omega
    have hq_quo : ∃ k, p = 6 * k + 1 ∨ p = 6 * k + 5 := ⟨p / 6, by omega⟩
    obtain ⟨k, hk | hk⟩ := hq_quo
    · have h26 : (2 ^ (6 * k + 1)) % 9 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hk] at hm9
      omega
    · have h26 : (2 ^ (6 * k + 5)) % 9 = 5 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hk] at hm9
      omega
  have hall : ∀ r : ℕ, r.Prime → r ∣ M → r % 8 = 1 ∨ r % 8 = 3 := by
    intro r hr hrd
    exact prime_dvd_two_pow_odd_add_one_mod8 hp_odd hr (hrd.trans ⟨3, by rw [hM, mul_comm]⟩)
  obtain ⟨q, hqp, hq8, hqd⟩ := exists_prime_mod8_eq3_of_mod8_eq3 M hM1 hM8 hall
  have hq3 : q ≠ 3 := fun h => hnot3 (h ▸ hqd)
  exact ⟨q, hqp, hq3, hq8, hqd⟩

private theorem odd_two_distinct_primes_impossible (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a p1 p2 : ℕ} (ha_odd : Odd a) (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (hd1 : p1 ∣ a) (hd2 : p2 ∣ a) (hwa : W (2 ^ a + 1) = a + 1) :
    False := by
  by_cases hp1_3 : p1 = 3
  · have hp2_ge5 : 5 ≤ p2 := by
      have := hp2.two_le
      have hp2_odd : Odd p2 := by
        rcases Nat.even_or_odd p2 with hev | hod
        · exfalso; have : Even a := hd2.elim fun t ht => by rw [ht]; exact hev.mul_right t
          exact (Nat.not_even_iff_odd.mpr ha_odd) this
        · exact hod
      have := Nat.odd_iff.mp hp2_odd
      omega
    have ha9 : 9 ≤ a := by
      have : p1 * p2 ∣ a := (hp1.coprime_iff_not_dvd.mpr (fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd))).mul_dvd_of_dvd_of_dvd hd1 hd2
      have hle : p1 * p2 ≤ a := Nat.le_of_dvd ha_odd.pos this
      nlinarith
    exact odd_three_dvd_impossible W hadd hW2 hshift ha9 ha_odd (hp1_3 ▸ hd1) hwa
  · by_cases hp2_3 : p2 = 3
    · have hp1_ge5 : 5 ≤ p1 := by
        have := hp1.two_le
        have hp1_odd : Odd p1 := by
          rcases Nat.even_or_odd p1 with hev | hod
          · exfalso; have : Even a := hd1.elim fun t ht => by rw [ht]; exact hev.mul_right t
            exact (Nat.not_even_iff_odd.mpr ha_odd) this
          · exact hod
        have := Nat.odd_iff.mp hp1_odd
        omega
      have ha9 : 9 ≤ a := by
        have : p1 * p2 ∣ a := (hp1.coprime_iff_not_dvd.mpr (fun hd =>
          hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd))).mul_dvd_of_dvd_of_dvd hd1 hd2
        have hle : p1 * p2 ≤ a := Nat.le_of_dvd ha_odd.pos this
        nlinarith
      exact odd_three_dvd_impossible W hadd hW2 hshift ha9 ha_odd (hp2_3 ▸ hd2) hwa
    · have hp1_odd : Odd p1 := by
        rcases Nat.even_or_odd p1 with hev | hod
        · exfalso; have : Even a := hd1.elim fun t ht => by rw [ht]; exact hev.mul_right t
          exact (Nat.not_even_iff_odd.mpr ha_odd) this
        · exact hod
      have hp2_odd : Odd p2 := by
        rcases Nat.even_or_odd p2 with hev | hod
        · exfalso; have : Even a := hd2.elim fun t ht => by rw [ht]; exact hev.mul_right t
          exact (Nat.not_even_iff_odd.mpr ha_odd) this
        · exact hod
      have hp1_5 : 5 ≤ p1 := by have := hp1.two_le; have := Nat.odd_iff.mp hp1_odd; omega
      have hp2_5 : 5 ≤ p2 := by have := hp2.two_le; have := Nat.odd_iff.mp hp2_odd; omega
      obtain ⟨q1, hq1p, hq1_ne3, hq1_8, hq1d⟩ := odd_prime_dvd_div3_mod8_eq3 p1 hp1 hp1_5
      obtain ⟨q2, hq2p, hq2_ne3, hq2_8, hq2d⟩ := odd_prime_dvd_div3_mod8_eq3 p2 hp2 hp2_5
      have hq1_diva : 2 ^ p1 + 1 ∣ 2 ^ a + 1 := by
        obtain ⟨t, ht⟩ := hd1
        have ht_odd : Odd t := by
          rcases Nat.even_or_odd t with hev | hod
          · exfalso; have : Even a := by rw [ht]; exact hev.mul_left p1
            exact (Nat.not_even_iff_odd.mpr ha_odd) this
          · exact hod
        rw [ht, pow_mul]
        simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow (2 ^ p1) 1
      have hq2_diva : 2 ^ p2 + 1 ∣ 2 ^ a + 1 := by
        obtain ⟨t, ht⟩ := hd2
        have ht_odd : Odd t := by
          rcases Nat.even_or_odd t with hev | hod
          · exfalso; have : Even a := by rw [ht]; exact hev.mul_left p2
            exact (Nat.not_even_iff_odd.mpr ha_odd) this
          · exact hod
        rw [ht, pow_mul]
        simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow (2 ^ p2) 1
      have h3_p1 : 3 ∣ 2 ^ p1 + 1 := three_dvd_two_pow_odd_add_one hp1_odd
      have h3_p2 : 3 ∣ 2 ^ p2 + 1 := three_dvd_two_pow_odd_add_one hp2_odd
      have hq1_full : q1 ∣ (2 ^ a + 1) / 3 := by
        have h1 : 3 * q1 ∣ 2 ^ p1 + 1 := Nat.mul_dvd_of_dvd_div h3_p1 hq1d
        exact Nat.dvd_div_of_mul_dvd (h1.trans hq1_diva)
      have hq2_full : q2 ∣ (2 ^ a + 1) / 3 := by
        have h1 : 3 * q2 ∣ 2 ^ p2 + 1 := Nat.mul_dvd_of_dvd_div h3_p2 hq2d
        exact Nat.dvd_div_of_mul_dvd (h1.trans hq2_diva)
      have hq_ne : q1 ≠ q2 := by
        intro heq
        subst heq
        have hd_p1 : q1 ∣ 2 ^ p1 + 1 := dvd_trans (dvd_mul_left q1 3) (Nat.mul_dvd_of_dvd_div h3_p1 hq1d)
        have hd_p2 : q1 ∣ 2 ^ p2 + 1 := dvd_trans (dvd_mul_left q1 3) (Nat.mul_dvd_of_dvd_div h3_p2 hq2d)
        have : Fact q1.Prime := ⟨hq1p⟩
        have hz1 : (2 : ZMod q1) ^ (2 * p1) = 1 := by
          have h0 : ((2 ^ p1 + 1 : ℕ) : ZMod q1) = 0 := (ZMod.natCast_eq_zero_iff _ q1).mpr hd_p1
          push_cast at h0
          have hneg : (2 : ZMod q1) ^ p1 = -1 := eq_neg_of_add_eq_zero_left h0
          rw [mul_comm, pow_mul, hneg]
          ring
        have hz2 : (2 : ZMod q1) ^ (2 * p2) = 1 := by
          have h0 : ((2 ^ p2 + 1 : ℕ) : ZMod q1) = 0 := (ZMod.natCast_eq_zero_iff _ q1).mpr hd_p2
          push_cast at h0
          have hneg : (2 : ZMod q1) ^ p2 = -1 := eq_neg_of_add_eq_zero_left h0
          rw [mul_comm, pow_mul, hneg]
          ring
        have ho1 : orderOf (2 : ZMod q1) ∣ 2 * p1 := orderOf_dvd_iff_pow_eq_one.mpr hz1
        have ho2 : orderOf (2 : ZMod q1) ∣ 2 * p2 := orderOf_dvd_iff_pow_eq_one.mpr hz2
        have hcop : Nat.Coprime p1 p2 := hp1.coprime_iff_not_dvd.mpr fun h =>
          hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h)
        have hgcd : Nat.gcd (2 * p1) (2 * p2) = 2 := by
          rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        have ho_gcd : orderOf (2 : ZMod q1) ∣ 2 := hgcd ▸ Nat.dvd_gcd ho1 ho2
        have hsq1 : (2 : ZMod q1) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_gcd
        have h3dvd : q1 ∣ 3 := by
          have h0 : ((3 : ℕ) : ZMod q1) = 0 := by
            push_cast
            have : (3 : ZMod q1) = (2 : ZMod q1) ^ 2 - 1 := by norm_num
            rw [this, hsq1, sub_self]
          exact (ZMod.natCast_eq_zero_iff 3 q1).mp h0
        exact hq1_ne3 ((Nat.prime_dvd_prime_iff_eq hq1p (by decide)).mp h3dvd)
      have hmul_div : q1 * q2 ∣ (2 ^ a + 1) / 3 :=
        (hq1p.coprime_iff_not_dvd.mpr fun h =>
          hq_ne ((Nat.prime_dvd_prime_iff_eq hq1p hq2p).mp h)).mul_dvd_of_dvd_of_dvd hq1_full hq2_full
      have h3_2a1 : 3 ∣ 2 ^ a + 1 := h3_p1.trans hq1_diva
      exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa hq1p hq2p hq1_8 hq2_8 hmul_div h3_2a1

private theorem odd_is_prime_pow (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) = a + 1) :
    ∃ p k : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ k ∧ a = p ^ k := by
  have ha1 : a ≠ 1 := by omega
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  have hp_odd : Odd p := by
    rcases Nat.even_or_odd p with hev | hod
    · exfalso; have : Even a := hpa.elim fun t ht => by rw [ht]; exact hev.mul_right t
      exact (Nat.not_even_iff_odd.mpr ha_odd) this
    · exact hod
  have hp3 : p ≠ 3 := fun h => odd_three_dvd_impossible W hadd hW2 hshift ha9 ha_odd (h ▸ hpa) hwa
  have hp5 : 5 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
  have honly : ∀ q : ℕ, q.Prime → q ∣ a → q = p := by
    intro q hqp hqd
    by_contra hne
    exact odd_two_distinct_primes_impossible W hadd hW2 hshift ha_odd hp hqp (Ne.symm hne) hpa hqd hwa
  have ha0 : a ≠ 0 := by omega
  have hfac_eq : a = p ^ a.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
    rw [Finsupp.prod, Nat.support_factorization]
    have hsupp : a.primeFactors = {p} := by
      ext q
      simp only [Nat.mem_primeFactors, ne_eq, ha0, not_false_eq_true, and_true, mem_singleton]
      exact ⟨fun ⟨hqp, hqd⟩ => honly q hqp hqd, fun h => h ▸ ⟨hp, hpa⟩⟩
    rw [hsupp, prod_singleton]
  have hk1 : 1 ≤ a.factorization p := Nat.Prime.factorization_pos_of_dvd hp ha0 hpa
  exact ⟨p, a.factorization p, hp, hp5, hk1, hfac_eq⟩

private theorem odd_unique_mod8_eq3_factor (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) = a + 1) :
    (∃! q : ℕ, q.Prime ∧ q % 8 = 3 ∧ q ∣ (2 ^ a + 1) / 3) ∧
    (∀ q : ℕ, q.Prime → q % 8 = 3 → ¬ q ^ 2 ∣ (2 ^ a + 1) / 3) ∧
    (∀ q : ℕ, q.Prime → q ∣ (2 ^ a + 1) / 3 → q % 8 = 1 ∨ q % 8 = 3) := by
  have h3a : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one ha_odd
  obtain ⟨M, hM⟩ := id h3a
  have hMeq : (2 ^ a + 1) / 3 = M := by rw [hM, Nat.mul_div_cancel_left _ (by decide)]
  rw [hMeq]
  have h8 : 8 ∣ 2 ^ a := by
    obtain ⟨s, hs⟩ : ∃ s, a = s + 3 := ⟨a - 3, by omega⟩
    rw [hs, pow_add]
    exact dvd_mul_left 8 (2 ^ s)
  have hM1 : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    exact Nat.succ_ne_zero _ hM
  have hM8 : M % 8 = 3 := by
    obtain ⟨t, ht⟩ := h8
    have : (3 * M) % 8 = 1 := by rw [← hM, ht]; omega
    omega
  have hall : ∀ q : ℕ, q.Prime → q ∣ M → q % 8 = 1 ∨ q % 8 = 3 := by
    intro q hqp hqd
    exact prime_dvd_two_pow_odd_add_one_mod8 ha_odd hqp (hqd.trans ⟨3, by rw [hM, mul_comm]⟩)
  obtain ⟨q0, hq0p, hq0_8, hq0_d⟩ := exists_prime_mod8_eq3_of_mod8_eq3 M hM1 hM8 hall
  refine ⟨⟨q0, ⟨hq0p, hq0_8, hq0_d⟩, ?_⟩, ?_, hall⟩
  · intro q1 ⟨hq1p, hq1_8, hq1_d⟩
    by_contra hne
    have hmul : q1 * q0 ∣ M :=
      (hq1p.coprime_iff_not_dvd.mpr fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq hq1p hq0p).mp h)).mul_dvd_of_dvd_of_dvd hq1_d hq0_d
    exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa hq1p hq0p hq1_8 hq0_8
      (hMeq ▸ hmul) h3a
  · intro q hqp hq8 hsq
    rw [sq] at hsq
    exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa hqp hqp hq8 hq8
      (hMeq ▸ hsq) h3a

private lemma wagstaff_prime_recursion (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha5 : 5 ≤ a) (ha_odd : Odd a) (hwp : ((2 ^ a + 1) / 3).Prime) :
    W (2 ^ a + 1) = 2 + W (2 ^ (a - 2) + 1) := by
  have h3a : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one ha_odd
  let q := (2 ^ a + 1) / 3
  have hqeq : 2 ^ a + 1 = 3 * q := (Nat.mul_div_cancel' h3a).symm
  have hq0 : q ≠ 0 := hwp.ne_zero
  have hq_odd : Odd q := by
    rcases Nat.even_or_odd q with hev | hod
    · exfalso
      have : 2 ∣ 2 ^ a + 1 := by rw [hqeq]; exact dvd_mul_of_dvd_right hev.two_dvd 3
      have ha1 : 1 ≤ a := by omega
      rw [show a = (a - 1) + 1 by omega, pow_succ] at this
      omega
    · exact hod
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq_odd
    exact (by decide : ¬ Odd 2) hq_odd
  have hW3 : W 3 = 2 := by
    rw [hshift 3 (by decide) (by decide)]
    change W (2 * 2) = 2
    rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
  have ha_sub : 4 * (2 ^ (a - 2) + 1) = 2 ^ a + 4 := by
    have : a = (a - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  have h3_sub : 3 ∣ 2 ^ (a - 2) + 1 :=
    three_dvd_two_pow_odd_add_one (by obtain ⟨k, hk⟩ := ha_odd; exact ⟨k - 1, by omega⟩)
  have hq1_eq : q + 1 = 4 * ((2 ^ (a - 2) + 1) / 3) := by
    have hmul : 3 * (q + 1) = 3 * (4 * ((2 ^ (a - 2) + 1) / 3)) := by
      have hc := Nat.mul_div_cancel' h3_sub
      calc 3 * (q + 1) = 3 * q + 3 := by ring
        _ = 2 ^ a + 4 := by rw [← hqeq]
        _ = 4 * (2 ^ (a - 2) + 1) := ha_sub.symm
        _ = 4 * (3 * ((2 ^ (a - 2) + 1) / 3)) := by rw [hc]
        _ = 3 * (4 * ((2 ^ (a - 2) + 1) / 3)) := by ring
    exact Nat.mul_left_cancel (by decide) hmul
  have hW4 : W 4 = 2 := by
    change W (2 * 2) = 2
    rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
  have hq_sub0 : (2 ^ (a - 2) + 1) / 3 ≠ 0 := by
    have hle : 3 ≤ 2 ^ (a - 2) + 1 := by
      have : 2 ^ 3 ≤ 2 ^ (a - 2) := pow_le_pow_right₀ (by decide) (by omega)
      omega
    exact (Nat.div_pos hle (by decide)).ne'
  have hWsub : W (2 ^ (a - 2) + 1) = 2 + W ((2 ^ (a - 2) + 1) / 3) := by
    conv_lhs => rw [← Nat.mul_div_cancel' h3_sub]
    rw [hadd 3 _ (by decide) hq_sub0, hW3]
  rw [hqeq, hadd 3 q (by decide) hq0, hW3, hshift q hwp hq2, hq1_eq,
    hadd 4 _ (by decide) hq_sub0, hW4, hWsub]

private theorem wagstaff_mod6_eq5_impossible (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha11 : 11 ≤ a) (ha6 : a % 6 = 5) (hwa : W (2 ^ a + 1) = a + 1) :
    ¬ ((2 ^ a + 1) / 3).Prime := by
  intro hwp
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hrec := wagstaff_prime_recursion W hadd hW2 hshift (by omega) ha_odd hwp
  have h3a2 : 3 ∣ a - 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have ha2_odd : Odd (a - 2) := by
    obtain ⟨k, hk⟩ := ha_odd
    exact ⟨k - 1, by omega⟩
  have ha2_9 : 9 ≤ a - 2 := by omega
  have hw_sub : W (2 ^ (a - 2) + 1) = (a - 2) + 1 := by omega
  exact odd_three_dvd_impossible W hadd hW2 hshift ha2_9 ha2_odd h3a2 hw_sub

private lemma odd_pow_add_one_div_odd {p s : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∃ Q : ℕ, Odd Q ∧ (2 ≤ s + 1 → 1 < Q) ∧ p ^ (2 * s + 1) + 1 = (p + 1) * Q := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  induction s with
  | zero => exact ⟨1, by decide, fun h => by omega, by ring⟩
  | succ s ih =>
    obtain ⟨Q, hQ_odd, _, hQ_eq⟩ := ih
    have hps : p ^ 2 * Q ≥ p - 1 := by
      have hQ1 : 1 ≤ Q := hQ_odd.pos
      have hp2 : p ≤ p ^ 2 := by nlinarith
      have hmul : p ≤ p ^ 2 * Q := hp2.trans (Nat.le_mul_of_pos_right _ hQ1)
      omega
    refine ⟨p ^ 2 * Q - (p - 1), ?_, ?_, ?_⟩
    · have hp2_odd : Odd (p ^ 2) := hp_odd.pow
      have hprod_odd : Odd (p ^ 2 * Q) := hp2_odd.mul hQ_odd
      have hpm1_even : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
      rcases hprod_odd with ⟨u, hu⟩
      rcases hpm1_even with ⟨v, hv⟩
      exact ⟨u - v, by omega⟩
    · intro _
      have hQ1 : 1 ≤ Q := hQ_odd.pos
      have hp2 : p + 2 ≤ p ^ 2 := by nlinarith
      have hmul : p + 2 ≤ p ^ 2 * Q := hp2.trans (Nat.le_mul_of_pos_right _ hQ1)
      omega
    · have hp1 : 1 ≤ p := by omega
      zify [hps, hp1]
      have hz : ((p : ℤ) ^ (2 * s + 1) + 1) = (p + 1) * Q := by exact_mod_cast hQ_eq
      calc (p : ℤ) ^ (2 * (s + 1) + 1) + 1
          = p ^ 2 * (p ^ (2 * s + 1) + 1) - (p ^ 2 - 1) := by ring
        _ = p ^ 2 * ((p + 1) * Q) - (p + 1) * (p - 1) := by rw [hz]; ring
        _ = (p + 1) * (p ^ 2 * Q - (p - 1)) := by ring

private lemma two_pow_sub_one_eq_prime_forces_prime {r p : ℕ} (hr : 2 ≤ r)
    (hp : p.Prime) (heq : 2 ^ r - 1 = p) :
    r.Prime := by
  by_contra hcomp
  have hr1 : r ≠ 1 := by omega
  obtain ⟨m, hmr⟩ := Nat.exists_prime_and_dvd hr1
  have hne : m ≠ r := fun h => hcomp (h ▸ hmr.1)
  obtain ⟨t, ht⟩ := hmr.2
  have hm2 : 2 ≤ m := hmr.1.two_le
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> simp at ht <;> omega
  have hdiv : 2 ^ m - 1 ∣ 2 ^ r - 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ m) 1 t
  rw [heq] at hdiv
  have h3_le : 3 ≤ 2 ^ m - 1 := by
    have : 2 ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by decide) hm2
    omega
  have hlt : 2 ^ m - 1 < 2 ^ r - 1 := by
    have : m < r := by
      rw [ht]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    have hpow : 2 ^ m < 2 ^ r := Nat.pow_lt_pow_right (by decide) this
    omega
  rw [heq] at hlt
  rcases (Nat.dvd_prime hp).mp hdiv with h1 | hp'
  · omega
  · omega

private theorem fermat_prime_r_constraint (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {r : ℕ} (hr4 : 4 ≤ r) (hfp : (2 ^ (2 ^ r) + 1).Prime) (hw : W (2 ^ (2 ^ r) + 1) = 2 ^ r + 1) :
    r.Prime ∧ Odd r ∧ ∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ 2 ^ r - 1 = p ^ k := by
  let F := 2 ^ (2 ^ r) + 1
  have hF2 : F ≠ 2 := by
    have : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
    have : 2 ^ 16 ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by decide) this
    omega
  have hF1 : 2 ^ (2 ^ r) + 1 + 1 = 2 * (2 ^ (2 ^ r - 1) + 1) := by
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
    ring
  have hW_sub : W (2 ^ (2 ^ r - 1) + 1) = (2 ^ r - 1) + 1 := by
    have hsub0 : 2 ^ (2 ^ r - 1) + 1 ≠ 0 := Nat.succ_ne_zero _
    have h1 := hshift F hfp hF2
    dsimp [F] at h1
    rw [hw, hF1, hadd 2 _ two_ne_zero hsub0, hW2] at h1
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hr16 : 16 ≤ 2 ^ r := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
  have ha9 : 9 ≤ 2 ^ r - 1 := by omega
  have ha_odd : Odd (2 ^ r - 1) := by
    have hev : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hev
    exact ⟨t - 1, by omega⟩
  obtain ⟨p, k, hp, hp5, hk1, heq⟩ :=
    odd_is_prime_pow W hadd hW2 hshift ha9 ha_odd hW_sub
  have hp7 : 7 ≤ p := by
    by_cases hp_eq5 : p = 5
    · exfalso
      rw [hp_eq5] at heq
      have h8 : 8 ∣ 2 ^ r := by
        obtain ⟨s, hs⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
        rw [hs, pow_add]
        exact dvd_mul_left 8 (2 ^ s)
      have h5m : ∀ t : ℕ, 5 ^ t % 8 = 1 ∨ 5 ^ t % 8 = 5 := by
        intro t
        induction t with
        | zero => left; norm_num
        | succ m ih =>
          rw [pow_succ, Nat.mul_mod]
          rcases ih with h | h <;> simp [h]
      rcases h5m k with h51 | h55 <;> omega
    · have := hp.two_le
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨s, hs⟩ | hod
    · exfalso
      have h4 : 4 ∣ 2 ^ r := by
        obtain ⟨u, hu⟩ : ∃ u, r = u + 2 := ⟨r - 2, by omega⟩
        rw [hu, pow_add]
        exact dvd_mul_left 4 (2 ^ u)
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have hsq4 : (p ^ k) % 4 = 1 := by
        rw [hs, ← two_mul, pow_mul, Nat.pow_mod]
        have h24 : (p ^ 2) % 4 = 1 := by
          obtain ⟨t, rfl⟩ := hp_odd
          have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
          rw [this]; omega
        rw [h24, one_pow]; norm_num
      omega
    · exact hod
  obtain ⟨s, hs⟩ := hk_odd
  obtain ⟨Q, hQ_odd, hQ_gt1, hQ_eq⟩ := odd_pow_add_one_div_odd hp hp7 (s := s)
  have hQ_dvd : Q ∣ 2 ^ r := by
    have : (p + 1) * Q = 2 ^ r := by
      rw [← hQ_eq, ← hs, ← heq]
      omega
    exact ⟨p + 1, by rw [← this, mul_comm]⟩
  have hQ1 : Q = 1 := by
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hQ_dvd
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero]
    · exfalso
      have hev : Even (2 ^ j) := even_iff_two_dvd.mpr (dvd_pow_self 2 hj0)
      exact (Nat.not_even_iff_odd.mpr hQ_odd) hev
  have hs0 : s = 0 := by
    by_contra hsn0
    have := hQ_gt1 (by omega)
    omega
  have hk_eq1 : k = 1 := by omega
  have hr_prime : r.Prime := two_pow_sub_one_eq_prime_forces_prime (by omega) hp (by rw [heq, hk_eq1, pow_one])
  have hr_odd : Odd r := hr_prime.odd_of_ne_two (by omega)
  exact ⟨hr_prime, hr_odd, p, k, hp, hp7, hk1, heq⟩

end GeneralTheory

section Witnesses

private lemma w_step (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {L : List (ℕ × ℕ)}
    (hprod : p + 1 = (L.map (fun x => x.1 ^ x.2)).prod)
    (hsum : (L.map (fun x => x.2 * W x.1)).sum = n)
    (hne : ∀ x ∈ L, x.1 ≠ 0) :
    W p = n := by
  have helper : ∀ (K : List (ℕ × ℕ)), (∀ x ∈ K, x.1 ≠ 0) →
      W ((K.map (fun x => x.1 ^ x.2)).prod) = (K.map (fun x => x.2 * W x.1)).sum := by
    intro K
    induction K with
    | nil =>
      intro _
      simp [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_one W hadd]
    | cons x xs ih =>
      intro hx
      have hx0 : x.1 ≠ 0 := hx x (by simp)
      have hxs0 : ∀ y ∈ xs, y.1 ≠ 0 := fun y hy => hx y (by simp [hy])
      have hp1 : x.1 ^ x.2 ≠ 0 := pow_ne_zero _ hx0
      have hlist_ne : ∀ (K : List (ℕ × ℕ)), (∀ y ∈ K, y.1 ≠ 0) →
          (K.map (fun y => y.1 ^ y.2)).prod ≠ 0 := by
        intro K
        induction K with
        | nil => intro _; simp
        | cons y ys ihy =>
          intro hy
          simp only [List.map_cons, List.prod_cons]
          exact mul_ne_zero (pow_ne_zero _ (hy y (by simp))) (ihy (fun z hz => hy z (by simp [hz])))
      have hp2' : (xs.map (fun y => y.1 ^ y.2)).prod ≠ 0 := hlist_ne xs hxs0
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [hadd _ _ hp1 hp2', OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd x.1 hx0 x.2, ih hxs0]
  rw [hshift p hp hp2, hprod, helper L hne, hsum]

private lemma p2 : Nat.Prime 2 := Nat.prime_two
private lemma p3 : Nat.Prime 3 := by norm_num
private lemma p5 : Nat.Prime 5 := by norm_num
private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p11 : Nat.Prime 11 := by norm_num
private lemma p13 : Nat.Prime 13 := by norm_num
private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p23 : Nat.Prime 23 := by norm_num
private lemma p29 : Nat.Prime 29 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p41 : Nat.Prime 41 := by norm_num
private lemma p43 : Nat.Prime 43 := by norm_num
private lemma p47 : Nat.Prime 47 := by norm_num
private lemma p53 : Nat.Prime 53 := by norm_num
private lemma p59 : Nat.Prime 59 := by norm_num
private lemma p71 : Nat.Prime 71 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p83 : Nat.Prime 83 := by norm_num
private lemma p89 : Nat.Prime 89 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num
private lemma p107 : Nat.Prime 107 := by norm_num
private lemma p109 : Nat.Prime 109 := by norm_num
private lemma p137 : Nat.Prime 137 := by norm_num
private lemma p139 : Nat.Prime 139 := by norm_num
private lemma p149 : Nat.Prime 149 := by norm_num
private lemma p199 : Nat.Prime 199 := by norm_num
private lemma p229 : Nat.Prime 229 := by norm_num
private lemma p239 : Nat.Prime 239 := by norm_num
private lemma p241 : Nat.Prime 241 := by norm_num
private lemma p251 : Nat.Prime 251 := by norm_num
private lemma p257 : Nat.Prime 257 := by norm_num
private lemma p271 : Nat.Prime 271 := by norm_num
private lemma p277 : Nat.Prime 277 := by norm_num
private lemma p283 : Nat.Prime 283 := by norm_num
private lemma p331 : Nat.Prime 331 := by norm_num
private lemma p353 : Nat.Prime 353 := by norm_num
private lemma p367 : Nat.Prime 367 := by norm_num
private lemma p397 : Nat.Prime 397 := by norm_num
private lemma p457 : Nat.Prime 457 := by norm_num
private lemma p641 : Nat.Prime 641 := by norm_num
private lemma p683 : Nat.Prime 683 := by norm_num
private lemma p743 : Nat.Prime 743 := by norm_num
private lemma p859 : Nat.Prime 859 := by norm_num
private lemma p1259 : Nat.Prime 1259 := by norm_num

private lemma p2203 : Nat.Prime 2203 :=
  prime_of_lucas 2203 5 [2, 3, 367] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> [exact p2; exact p3; exact p367]) rfl rfl

private lemma p2731 : Nat.Prime 2731 :=
  prime_of_lucas 2731 3 [2, 3, 5, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p3; exact p5; exact p7; exact p13]) rfl rfl

private lemma p3671 : Nat.Prime 3671 :=
  prime_of_lucas 3671 13 [2, 5, 367] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> [exact p2; exact p5; exact p367]) rfl rfl

private lemma p3823 : Nat.Prime 3823 :=
  prime_of_lucas 3823 3 [2, 3, 7, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p3; exact p7; exact p7; exact p13]) rfl rfl

private lemma p5153 : Nat.Prime 5153 :=
  prime_of_lucas 5153 5 [2, 2, 2, 2, 2, 7, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p2; exact p2; exact p2; exact p2; exact p7; exact p23]) rfl rfl

private lemma p5419 : Nat.Prime 5419 :=
  prime_of_lucas 5419 3 [2, 3, 3, 7, 43] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p3; exact p3; exact p7; exact p43]) rfl rfl

private lemma p11131 : Nat.Prime 11131 :=
  prime_of_lucas 11131 2 [2, 3, 5, 7, 53] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p3; exact p5; exact p7; exact p53]) rfl rfl

private lemma p13709 : Nat.Prime 13709 :=
  prime_of_lucas 13709 2 [2, 2, 23, 149] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> [exact p2; exact p2; exact p23; exact p149]) rfl rfl

private lemma p30841 : Nat.Prime 30841 :=
  prime_of_lucas 30841 7 [2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p2; exact p2; exact p3; exact p5; exact p257]) rfl rfl

private lemma p36709 : Nat.Prime 36709 :=
  prime_of_lucas 36709 2 [2, 2, 3, 7, 19, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p2; exact p3; exact p7; exact p19; exact p23]) rfl rfl

private lemma p43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 [2, 5, 17, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> [exact p2; exact p5; exact p17; exact p257]) rfl rfl

private lemma p61681 : Nat.Prime 61681 :=
  prime_of_lucas 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> [exact p2; exact p2; exact p2; exact p2; exact p3; exact p5; exact p257]) rfl rfl

private lemma p65537 : Nat.Prime 65537 :=
  prime_of_lucas 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact p2) rfl rfl

private lemma p114689 : Nat.Prime 114689 :=
  prime_of_lucas 114689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p7) rfl rfl

private lemma p137089 : Nat.Prime 137089 :=
  prime_of_lucas 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p17) rfl rfl

private lemma p174763 : Nat.Prime 174763 :=
  prime_of_lucas 174763 17 [2, 3, 3, 7, 19, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p19 | exact p73) rfl rfl

private lemma p274177 : Nat.Prime 274177 :=
  prime_of_lucas 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p7 | exact p17) rfl rfl

private lemma p319489 : Nat.Prime 319489 :=
  prime_of_lucas 319489 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p3 | exact p13) rfl rfl

private lemma p2424833 : Nat.Prime 2424833 :=
  prime_of_lucas 2424833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p37) rfl rfl

private lemma p2796203 : Nat.Prime 2796203 :=
  prime_of_lucas 2796203 5 [2, 23, 89, 683] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> [exact p2; exact p23; exact p89; exact p683]) rfl rfl

private lemma p45592577 : Nat.Prime 45592577 :=
  prime_of_lucas 45592577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11131] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p2 | exact p11131) rfl rfl

private lemma kill_by_half_witness (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1))
    {a m p wp : ℕ} (hwa : W (2 ^ a + 1) = a + 1) (hma : m ∣ a) (hodd : Odd (a / m))
    (hp_lt : 1 < p) (hpow : modPow p 2 m = p - 1) (hwp : W p = wp) (hkill : 2 * p ≤ 2 ^ wp) :
    False := by
  obtain ⟨t, ht⟩ := hma
  have hm0 : m ≠ 0 := by intro h; rw [h] at ht; simp [ht] at hodd
  rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hm0)] at hodd
  have hdvd_m : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ m) 1
  have hpd : p ∣ 2 ^ a + 1 := (modPow_dvd_two_pow_add_one hp_lt hpow).trans hdvd_m
  have hlt := two_pow_weight_lt_two_mul_of_dvd W hadd hW2 hshift hwa hpd
  rw [hwp] at hlt
  omega

private lemma kill_by_q_witness (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1))
    {a e m p wp : ℕ} (hwa : W (2 ^ a + 1) = a + 1)
    (hea : e ∣ a) (hodde : Odd (a / e)) (hma : m ∣ a) (hoddm : Odd (a / m))
    (hq : (2 ^ e + 1).Prime) (hwq : W (2 ^ e + 1) = e + 1)
    (hp : p.Prime) (hne : p ≠ 2 ^ e + 1) (hpow : modPow p 2 m = p - 1) (hwp : W p = wp)
    (hkill : (2 ^ e + 1) * p ≤ 2 ^ e * 2 ^ wp) :
    False := by
  obtain ⟨t1, ht1⟩ := hea
  have he0 : e ≠ 0 := by intro h; rw [h] at ht1; simp [ht1] at hodde
  rw [ht1, Nat.mul_div_cancel_left t1 (Nat.pos_of_ne_zero he0)] at hodde
  have hqd : 2 ^ e + 1 ∣ 2 ^ a + 1 := by
    rw [ht1, pow_mul]
    simpa only [one_pow] using hodde.nat_add_dvd_pow_add_pow (2 ^ e) 1
  obtain ⟨t2, ht2⟩ := hma
  have hm0 : m ≠ 0 := by intro h; rw [h] at ht2; simp [ht2] at hoddm
  rw [ht2, Nat.mul_div_cancel_left t2 (Nat.pos_of_ne_zero hm0)] at hoddm
  have hpd : p ∣ 2 ^ a + 1 := by
    have hd_m : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
      rw [ht2, pow_mul]
      simpa only [one_pow] using hoddm.nat_add_dvd_pow_add_pow (2 ^ m) 1
    exact (modPow_dvd_two_pow_add_one hp.one_lt hpow).trans hd_m
  have hcop : Nat.Coprime (2 ^ e + 1) p := hq.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hmul : (2 ^ e + 1) * p ∣ 2 ^ a + 1 := hcop.mul_dvd_of_dvd_of_dvd hqd hpd
  have hlt := two_pow_weight_lt_two_mul_of_dvd W hadd hW2 hshift hwa hmul
  rw [hadd _ p (Nat.succ_ne_zero _) hp.ne_zero, hwq, hwp] at hlt
  have hlhs : 2 ^ (e + 1 + wp) = 2 * (2 ^ e * 2 ^ wp) := by
    rw [pow_add, pow_add, pow_one]; ring
  rw [hlhs] at hlt
  have hle : 2 * ((2 ^ e + 1) * p) ≤ 2 * (2 ^ e * 2 ^ wp) := Nat.mul_le_mul_left 2 hkill
  omega

private lemma kill_fermat_r (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1))
    {a r u p wp : ℕ} (hwa : W (2 ^ a + 1) = a + 1)
    (haru : a = 2 ^ r * u) (hu_odd : Odd u)
    (hp_lt : 1 < p) (hsq : sqMod p 2 r = p - 1) (hwp : W p = wp) (hkill : 2 * p ≤ 2 ^ wp) :
    False := by
  have hdvd_f : 2 ^ (2 ^ r) + 1 ∣ 2 ^ a + 1 := by
    rw [haru, pow_mul]
    simpa only [one_pow] using hu_odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ r)) 1
  have hpd : p ∣ 2 ^ a + 1 := (sqMod_dvd_two_pow_add_one hp_lt hsq).trans hdvd_f
  have hlt := two_pow_weight_lt_two_mul_of_dvd W hadd hW2 hshift hwa hpd
  rw [hwp] at hlt
  omega

end Witnesses

section ExhaustElimination

private lemma odd_witness_a_kills (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a p k : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) = a + 1)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk1 : 1 ≤ k) (heq : a = p ^ k) :
    7 ≤ p ∧ p ∉ ({11, 13, 17, 19, 23, 29, 41, 47} : Finset ℕ) := by
  have hpa : p ∣ a := by
    rw [heq]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact dvd_pow_self p (by omega)
  have hp_div : Odd (a / p) := by
    rw [heq]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    exact (hp.odd_of_ne_two (by omega)).pow
  have hW3 : W 3 = 2 := w_step W hadd hshift p3 (by decide) (L:=[(2,2)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW5 : W 5 = 3 := w_step W hadd hshift p5 (by decide) (L:=[(2,1),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW7 : W 7 = 3 := w_step W hadd hshift p7 (by decide) (L:=[(2,3)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW11 : W 11 = 4 := w_step W hadd hshift p11 (by decide) (L:=[(2,2),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW17 : W 17 = 5 := w_step W hadd hshift p17 (by decide) (L:=[(2,1),(3,2)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW19 : W 19 = 5 := w_step W hadd hshift p19 (by decide) (L:=[(2,2),(5,1)]) (by norm_num) (by simp [hW2,hW5]) (by decide)
  have hW43 : W 43 = 6 := w_step W hadd hshift p43 (by decide) (L:=[(2,2),(11,1)]) (by norm_num) (by simp [hW2,hW11]) (by decide)
  have hW59 : W 59 = 7 := w_step W hadd hshift p59 (by decide) (L:=[(2,2),(3,1),(5,1)]) (by norm_num) (by simp [hW2,hW3,hW5]) (by decide)
  have hW71 : W 71 = 7 := w_step W hadd hshift p71 (by decide) (L:=[(2,3),(3,2)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW83 : W 83 = 7 := w_step W hadd hshift p83 (by decide) (L:=[(2,2),(3,1),(7,1)]) (by norm_num) (by simp [hW2,hW3,hW7]) (by decide)
  have hW271 : W 271 = 9 := w_step W hadd hshift p271 (by decide) (L:=[(2,4),(17,1)]) (by norm_num) (by simp [hW2,hW17]) (by decide)
  have hW283 : W 283 = 9 := w_step W hadd hshift p283 (by decide) (L:=[(2,2),(71,1)]) (by norm_num) (by simp [hW2,hW71]) (by decide)
  have hW331 : W 331 = 9 := w_step W hadd hshift p331 (by decide) (L:=[(2,2),(83,1)]) (by norm_num) (by simp [hW2,hW83]) (by decide)
  have hW683 : W 683 = 11 := w_step W hadd hshift p683 (by decide) (L:=[(2,2),(3,2),(19,1)]) (by norm_num) (by simp [hW2,hW3,hW19]) (by decide)
  have hW2731 : W 2731 = 13 := w_step W hadd hshift p2731 (by decide) (L:=[(2,2),(683,1)]) (by norm_num) (by simp [hW2,hW683]) (by decide)
  have hW5419 : W 5419 = 14 := w_step W hadd hshift p5419 (by decide) (L:=[(2,2),(5,1),(271,1)]) (by norm_num) (by simp [hW2,hW5,hW271]) (by decide)
  have hW43691 : W 43691 = 17 := w_step W hadd hshift p43691 (by decide) (L:=[(2,2),(3,1),(11,1),(331,1)]) (by norm_num) (by simp [hW2,hW3,hW11,hW331]) (by decide)
  have hW174763 : W 174763 = 19 := w_step W hadd hshift p174763 (by decide) (L:=[(2,2),(43691,1)]) (by norm_num) (by simp [hW2,hW43691]) (by decide)
  have hW2796203 : W 2796203 = 24 := w_step W hadd hshift p2796203 (by decide) (L:=[(2,2),(3,1),(43,1),(5419,1)]) (by norm_num) (by simp [hW2,hW3,hW43,hW5419]) (by decide)
  have hnot5 : p ≠ 5 := by
    intro hp_eq5
    subst hp_eq5
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      rw [this] at heq; omega
    have h25 : 25 ∣ a := by
      rw [heq]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [pow_add]
      exact dvd_mul_left (5 ^ 2) (5 ^ m)
    have h25_odd : Odd (a / 25) := by
      obtain ⟨t, ht⟩ := h25
      rw [ht, Nat.mul_div_cancel_left _ (by decide)]
      rcases Nat.even_or_odd t with hev | hod
      · exfalso; have : Even a := by rw [ht]; exact hev.mul_left 25
        exact (Nat.not_even_iff_odd.mpr ha_odd) this
      · exact hod
    have hd_25 : 2 ^ 25 + 1 ∣ 2 ^ a + 1 := by
      obtain ⟨t, ht⟩ := h25
      rw [ht, Nat.mul_div_cancel_left _ (by decide)] at h25_odd
      rw [ht, pow_mul]
      simpa only [one_pow] using h25_odd.nat_add_dvd_pow_add_pow (2 ^ 25) 1
    have hfact25 : 2 ^ 25 + 1 = 3 * (11 * 251 * 4051) := by norm_num
    have hd3 : 3 ∣ 2 ^ a + 1 := dvd_trans ⟨11 * 251 * 4051, hfact25⟩ hd_25
    have hmul : 11 * 251 ∣ (2 ^ a + 1) / 3 := by
      have hsub : 3 * (11 * 251) ∣ 2 ^ a + 1 :=
        dvd_trans ⟨4051, by rw [hfact25]; ring⟩ hd_25
      exact Nat.dvd_div_of_mul_dvd hsub
    exact odd_two_mod8_eq3_factors_impossible W hadd hW2 hshift hwa p11 p251
      (by decide) (by decide) hmul hd3
  have hp7 : 7 ≤ p := by
    have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  refine ⟨hp7, ?_⟩
  simp only [mem_insert, mem_singleton, not_or]
  have h1a : 1 ∣ a := one_dvd a
  have h1o : Odd (a / 1) := by simpa using ha_odd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h11; subst h11
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW683 (by decide)
  · intro h13; subst h13
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW2731 (by decide)
  · intro h17; subst h17
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW43691 (by decide)
  · intro h19; subst h19
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW174763 (by decide)
  · intro h23; subst h23
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW2796203 (by decide)
  · intro h29; subst h29
    exact kill_by_half_witness W hadd hW2 hshift hwa hpa hp_div (by decide) rfl hW59 (by decide)
  · intro h41; subst h41
    exact kill_by_q_witness W hadd hW2 hshift hwa h1a h1o hpa hp_div p3 hW3 p83 (by decide) rfl hW83 (by decide)
  · intro h47; subst h47
    exact kill_by_q_witness W hadd hW2 hshift hwa h1a h1o hpa hp_div p3 hW3 p283 (by decide) rfl hW283 (by decide)

private lemma even_low_r_kills (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u : ℕ} (ha9 : 9 ≤ a) (hwa : W (2 ^ a + 1) = a + 1)
    (hr : r ∈ ({1, 2, 3} : Finset ℕ)) (hu_odd : Odd u) (haru : a = 2 ^ r * u) :
    3 ≤ u ∧
    (∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ (2 ^ r) + 1) →
      2 ^ (2 ^ r) * 2 ^ W d < (2 ^ (2 ^ r) + 1) * d) ∧
    (r = 1 → ∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ u) ∧
    (r = 2 → ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 11 ∣ u) ∧
    (r = 3 → ¬ 3 ∣ u ∧ ¬ 7 ∣ u) := by
  have hu3 : 3 ≤ u := by
    have hu_mod2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> · norm_num at haru; omega
  have hW3 : W 3 = 2 := w_step W hadd hshift p3 (by decide) (L:=[(2,2)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW5 : W 5 = 3 := w_step W hadd hshift p5 (by decide) (L:=[(2,1),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW7 : W 7 = 3 := w_step W hadd hshift p7 (by decide) (L:=[(2,3)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW11 : W 11 = 4 := w_step W hadd hshift p11 (by decide) (L:=[(2,2),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW17 : W 17 = 5 := w_step W hadd hshift p17 (by decide) (L:=[(2,1),(3,2)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW19 : W 19 = 5 := w_step W hadd hshift p19 (by decide) (L:=[(2,2),(5,1)]) (by norm_num) (by simp [hW2,hW5]) (by decide)
  have hW23 : W 23 = 5 := w_step W hadd hshift p23 (by decide) (L:=[(2,3),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW29 : W 29 = 6 := w_step W hadd hshift p29 (by decide) (L:=[(2,1),(3,1),(5,1)]) (by norm_num) (by simp [hW2,hW3,hW5]) (by decide)
  have hW43 : W 43 = 6 := w_step W hadd hshift p43 (by decide) (L:=[(2,2),(11,1)]) (by norm_num) (by simp [hW2,hW11]) (by decide)
  have hW53 : W 53 = 7 := w_step W hadd hshift p53 (by decide) (L:=[(2,1),(3,3)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW59 : W 59 = 7 := w_step W hadd hshift p59 (by decide) (L:=[(2,2),(3,1),(5,1)]) (by norm_num) (by simp [hW2,hW3,hW5]) (by decide)
  have hW97 : W 97 = 7 := w_step W hadd hshift p97 (by decide) (L:=[(2,1),(7,2)]) (by norm_num) (by simp [hW2,hW7]) (by decide)
  have hW109 : W 109 = 8 := w_step W hadd hshift p109 (by decide) (L:=[(2,1),(5,1),(11,1)]) (by norm_num) (by simp [hW2,hW5,hW11]) (by decide)
  have hW137 : W 137 = 8 := w_step W hadd hshift p137 (by decide) (L:=[(2,1),(3,1),(23,1)]) (by norm_num) (by simp [hW2,hW3,hW23]) (by decide)
  have hW139 : W 139 = 8 := w_step W hadd hshift p139 (by decide) (L:=[(2,2),(5,1),(7,1)]) (by norm_num) (by simp [hW2,hW5,hW7]) (by decide)
  have hW199 : W 199 = 9 := w_step W hadd hshift p199 (by decide) (L:=[(2,3),(5,2)]) (by norm_num) (by simp [hW2,hW5]) (by decide)
  have hW229 : W 229 = 9 := w_step W hadd hshift p229 (by decide) (L:=[(2,1),(5,1),(23,1)]) (by norm_num) (by simp [hW2,hW5,hW23]) (by decide)
  have hW241 : W 241 = 9 := w_step W hadd hshift p241 (by decide) (L:=[(2,1),(11,2)]) (by norm_num) (by simp [hW2,hW11]) (by decide)
  have hW257 : W 257 = 9 := w_step W hadd hshift p257 (by decide) (L:=[(2,1),(3,1),(43,1)]) (by norm_num) (by simp [hW2,hW3,hW43]) (by decide)
  have hW277 : W 277 = 9 := w_step W hadd hshift p277 (by decide) (L:=[(2,1),(139,1)]) (by norm_num) (by simp [hW2,hW139]) (by decide)
  have hW353 : W 353 = 10 := w_step W hadd hshift p353 (by decide) (L:=[(2,1),(3,1),(59,1)]) (by norm_num) (by simp [hW2,hW3,hW59]) (by decide)
  have hW367 : W 367 = 9 := w_step W hadd hshift p367 (by decide) (L:=[(2,4),(23,1)]) (by norm_num) (by simp [hW2,hW23]) (by decide)
  have hW397 : W 397 = 10 := w_step W hadd hshift p397 (by decide) (L:=[(2,1),(199,1)]) (by norm_num) (by simp [hW2,hW199]) (by decide)
  have hW457 : W 457 = 10 := w_step W hadd hshift p457 (by decide) (L:=[(2,1),(229,1)]) (by norm_num) (by simp [hW2,hW229]) (by decide)
  have hW859 : W 859 = 11 := w_step W hadd hshift p859 (by decide) (L:=[(2,2),(5,1),(43,1)]) (by norm_num) (by simp [hW2,hW5,hW43]) (by decide)
  have hW2203 : W 2203 = 13 := w_step W hadd hshift p2203 (by decide) (L:=[(2,2),(19,1),(29,1)]) (by norm_num) (by simp [hW2,hW19,hW29]) (by decide)
  have hW5153 : W 5153 = 14 := w_step W hadd hshift p5153 (by decide) (L:=[(2,1),(3,1),(859,1)]) (by norm_num) (by simp [hW2,hW3,hW859]) (by decide)
  have hW30841 : W 30841 = 17 := w_step W hadd hshift p30841 (by decide) (L:=[(2,1),(7,1),(2203,1)]) (by norm_num) (by simp [hW2,hW7,hW2203]) (by decide)
  have hW61681 : W 61681 = 18 := w_step W hadd hshift p61681 (by decide) (L:=[(2,1),(30841,1)]) (by norm_num) (by simp [hW2,hW30841]) (by decide)
  have hm_div : 2 ^ r ∣ a := ⟨u, haru⟩
  have hm_odd : Odd (a / 2 ^ r) := by
    rw [haru, Nat.mul_div_cancel_left _ (by positivity)]
    exact hu_odd
  have hwm : W (2 ^ (2 ^ r) + 1) = 2 ^ r + 1 := by
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · simpa using hW5
    · simpa using hW17
    · simpa using hW257
  have hratio : ∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ (2 ^ r) + 1) →
      2 ^ (2 ^ r) * 2 ^ W d < (2 ^ (2 ^ r) + 1) * d := fun d hd =>
    ratio_floor_of_dvd_quot W hadd hW2 hshift hm_div hm_odd hwm hwa hd
  -- Helper converting `d0 | u` into `(2^r * d0) | a` and `Odd (a / (2^r * d0))`
  have lift_u : ∀ d0 : ℕ, d0 ∣ u → (2 ^ r * d0 ∣ a ∧ Odd (a / (2 ^ r * d0))) := by
    intro d0 hd0
    obtain ⟨t, ht⟩ := hd0
    have hd0_pos : 0 < d0 := by
      by_contra h0
      have : d0 = 0 := by omega
      rw [this, zero_mul] at ht
      rw [ht] at hu_odd
      simp at hu_odd
    have hmul : a = (2 ^ r * d0) * t := by rw [haru, ht]; ring
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with hev | hod
      · exfalso; have : Even u := by rw [ht]; exact hev.mul_left d0
        exact (Nat.not_even_iff_odd.mpr hu_odd) this
      · exact hod
    exact ⟨⟨t, hmul⟩, by rw [hmul, Nat.mul_div_cancel_left _ (mul_pos (by positivity) hd0_pos)]; exact ht_odd⟩
  refine ⟨hu3, hratio, ?_, ?_, ?_⟩
  · -- r = 1
    intro hr1
    subst hr1
    intro d hd_mem hdu
    have hm1_div : 2 ∣ a := ⟨u, by simpa using haru⟩
    have hm1_odd : Odd (a / 2) := by
      rw [show a = 2 * u by simpa using haru, Nat.mul_div_cancel_left _ (by decide)]
      exact hu_odd
    simp only [mem_insert, mem_singleton] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- d = 5 (25 | 2^10 + 1, W 25 = 6)
      obtain ⟨hmd, hmo⟩ := lift_u 5 hdu
      have hW25 : W 25 = 6 := by
        change W (5 * 5) = 6
        rw [hadd 5 5 (by decide) (by decide), hW5]
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW25 (by decide)
    · -- d = 7 (m=14, p=29)
      obtain ⟨hmd, hmo⟩ := lift_u 7 hdu
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW29 (by decide)
    · -- d = 9 (m=18, p=109)
      obtain ⟨hmd, hmo⟩ := lift_u 9 hdu
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW109 (by decide)
    · -- d = 11 (m=22, p=397)
      obtain ⟨hmd, hmo⟩ := lift_u 11 hdu
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW397 (by decide)
    · -- d = 13 (m=26, p=53)
      obtain ⟨hmd, hmo⟩ := lift_u 13 hdu
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW53 (by decide)
    · -- d = 17 (m=34, p=137, q=5)
      obtain ⟨hmd, hmo⟩ := lift_u 17 hdu
      exact kill_by_q_witness W hadd hW2 hshift hwa hm1_div hm1_odd hmd hmo p5 hW5 p137 (by decide) rfl hW137 (by decide)
    · -- d = 19 (m=38, p=229)
      obtain ⟨hmd, hmo⟩ := lift_u 19 hdu
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW229 (by decide)
    · -- d = 23 (m=46, p=277, q=5)
      obtain ⟨hmd, hmo⟩ := lift_u 23 hdu
      exact kill_by_q_witness W hadd hW2 hshift hwa hm1_div hm1_odd hmd hmo p5 hW5 p277 (by decide) rfl hW277 (by decide)
  · -- r = 2
    intro hr2
    subst hr2
    refine ⟨?_, ?_, ?_⟩
    · intro h3u; obtain ⟨hmd, hmo⟩ := lift_u 3 h3u
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW241 (by decide)
    · intro h5u; obtain ⟨hmd, hmo⟩ := lift_u 5 h5u
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW61681 (by decide)
    · intro h11u; obtain ⟨hmd, hmo⟩ := lift_u 11 h11u
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW353 (by decide)
  · -- r = 3
    intro hr3
    subst hr3
    refine ⟨?_, ?_⟩
    · intro h3u
      have hm1_div : 8 ∣ a := ⟨u, by simpa using haru⟩
      have hm1_odd : Odd (a / 8) := by
        rw [show a = 8 * u by simpa using haru, Nat.mul_div_cancel_left _ (by decide)]
        exact hu_odd
      obtain ⟨hmd, hmo⟩ := lift_u 3 h3u
      exact kill_by_q_witness W hadd hW2 hshift hwa hm1_div hm1_odd hmd hmo p257 hW257 p97 (by decide) rfl hW97 (by decide)
    · intro h7u; obtain ⟨hmd, hmo⟩ := lift_u 7 h7u
      exact kill_by_half_witness W hadd hW2 hshift hwa hmd hmo (by decide) rfl hW5153 (by decide)

private lemma sqmod_65537 : sqMod 65537 2 4 = 65537 - 1 := rfl
private lemma sqmod_641 : sqMod 641 2 5 = 641 - 1 := rfl
private lemma sqmod_274177 : sqMod 274177 2 6 = 274177 - 1 := rfl
private lemma sqmod_2424833 : sqMod 2424833 2 9 = 2424833 - 1 := rfl
private lemma sqmod_45592577 : sqMod 45592577 2 10 = 45592577 - 1 := rfl
private lemma sqmod_319489 : sqMod 319489 2 11 = 319489 - 1 := rfl
private lemma sqmod_114689 : sqMod 114689 2 12 = 114689 - 1 := rfl

private lemma high_r_w_base_a (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) :
    W 3 = 2 ∧ W 5 = 3 ∧ W 7 = 3 ∧ W 11 = 4 ∧ W 17 = 5 ∧ W 23 = 5 ∧ W 31 = 5 ∧
    W 43 = 6 ∧ W 107 = 8 ∧ W 229 = 9 ∧ W 239 = 9 ∧ W 331 = 9 ∧ W 457 = 10 ∧
    W 743 = 10 ∧ W 1259 = 12 := by
  have hW3 : W 3 = 2 := w_step W hadd hshift p3 (by decide) (L:=[(2,2)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW5 : W 5 = 3 := w_step W hadd hshift p5 (by decide) (L:=[(2,1),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW7 : W 7 = 3 := w_step W hadd hshift p7 (by decide) (L:=[(2,3)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW11 : W 11 = 4 := w_step W hadd hshift p11 (by decide) (L:=[(2,2),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW17 : W 17 = 5 := w_step W hadd hshift p17 (by decide) (L:=[(2,1),(3,2)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW23 : W 23 = 5 := w_step W hadd hshift p23 (by decide) (L:=[(2,3),(3,1)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW31 : W 31 = 5 := w_step W hadd hshift p31 (by decide) (L:=[(2,5)]) (by norm_num) (by simp [hW2]) (by decide)
  have hW43 : W 43 = 6 := w_step W hadd hshift p43 (by decide) (L:=[(2,2),(11,1)]) (by norm_num) (by simp [hW2,hW11]) (by decide)
  have hW83 : W 83 = 7 := w_step W hadd hshift p83 (by decide) (L:=[(2,2),(3,1),(7,1)]) (by norm_num) (by simp [hW2,hW3,hW7]) (by decide)
  have hW107 : W 107 = 8 := w_step W hadd hshift p107 (by decide) (L:=[(2,2),(3,3)]) (by norm_num) (by simp [hW2,hW3]) (by decide)
  have hW229 : W 229 = 9 := w_step W hadd hshift p229 (by decide) (L:=[(2,1),(5,1),(23,1)]) (by norm_num) (by simp [hW2,hW5,hW23]) (by decide)
  have hW239 : W 239 = 9 := w_step W hadd hshift p239 (by decide) (L:=[(2,4),(3,1),(5,1)]) (by norm_num) (by simp [hW2,hW3,hW5]) (by decide)
  have hW331 : W 331 = 9 := w_step W hadd hshift p331 (by decide) (L:=[(2,2),(83,1)]) (by norm_num) (by simp [hW2,hW83]) (by decide)
  have hW457 : W 457 = 10 := w_step W hadd hshift p457 (by decide) (L:=[(2,1),(229,1)]) (by norm_num) (by simp [hW2,hW229]) (by decide)
  have hW743 : W 743 = 10 := w_step W hadd hshift p743 (by decide) (L:=[(2,3),(3,1),(31,1)]) (by norm_num) (by simp [hW2,hW3,hW31]) (by decide)
  have hW1259 : W 1259 = 12 := w_step W hadd hshift p1259 (by decide) (L:=[(2,2),(3,2),(5,1),(7,1)]) (by norm_num) (by simp [hW2,hW3,hW5,hW7]) (by decide)
  exact ⟨hW3, hW5, hW7, hW11, hW17, hW23, hW31, hW43, hW107, hW229, hW239, hW331, hW457, hW743, hW1259⟩

private lemma high_r_w_fermat (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) :
    W 65537 = 18 ∧ W 641 = 11 ∧ W 274177 = 21 ∧ W 2424833 = 25 ∧
    W 45592577 = 30 ∧ W 319489 = 20 ∧ W 114689 = 19 := by
  obtain ⟨hW3, hW5, _, hW11, hW17, hW23, _, hW43, hW107, _, hW239, hW331, hW457, hW743, hW1259⟩ :=
    high_r_w_base_a W hadd hW2 hshift
  have hW3671 : W 3671 = 14 := w_step W hadd hshift p3671 (by decide) (L:=[(2,3),(3,3),(17,1)]) (by norm_num) (by simp [hW2,hW3,hW17]) (by decide)
  have hW3823 : W 3823 = 13 := w_step W hadd hshift p3823 (by decide) (L:=[(2,4),(239,1)]) (by norm_num) (by simp [hW2,hW239]) (by decide)
  have hW13709 : W 13709 = 16 := w_step W hadd hshift p13709 (by decide) (L:=[(2,1),(3,1),(5,1),(457,1)]) (by norm_num) (by simp [hW2,hW3,hW5,hW457]) (by decide)
  have hW36709 : W 36709 = 18 := w_step W hadd hshift p36709 (by decide) (L:=[(2,1),(5,1),(3671,1)]) (by norm_num) (by simp [hW2,hW5,hW3671]) (by decide)
  have hW65537 : W 65537 = 18 := w_step W hadd hshift p65537 (by decide) (L:=[(2,1),(3,2),(11,1),(331,1)]) (by norm_num) (by simp [hW2,hW3,hW11,hW331]) (by decide)
  have hW641 : W 641 = 11 := w_step W hadd hshift p641 (by decide) (L:=[(2,1),(3,1),(107,1)]) (by norm_num) (by simp [hW2,hW3,hW107]) (by decide)
  have hW137089 : W 137089 = 20 := w_step W hadd hshift p137089 (by decide) (L:=[(2,1),(5,1),(13709,1)]) (by norm_num) (by simp [hW2,hW5,hW13709]) (by decide)
  have hW274177 : W 274177 = 21 := w_step W hadd hshift p274177 (by decide) (L:=[(2,1),(137089,1)]) (by norm_num) (by simp [hW2,hW137089]) (by decide)
  have hW2424833 : W 2424833 = 25 := w_step W hadd hshift p2424833 (by decide) (L:=[(2,1),(3,2),(107,1),(1259,1)]) (by norm_num) (by simp [hW2,hW3,hW107,hW1259]) (by decide)
  have hW45592577 : W 45592577 = 30 := w_step W hadd hshift p45592577 (by decide) (L:=[(2,1),(3,3),(23,1),(36709,1)]) (by norm_num) (by simp [hW2,hW3,hW23,hW36709]) (by decide)
  have hW319489 : W 319489 = 20 := w_step W hadd hshift p319489 (by decide) (L:=[(2,1),(5,1),(43,1),(743,1)]) (by norm_num) (by simp [hW2,hW5,hW43,hW743]) (by decide)
  have hW114689 : W 114689 = 19 := w_step W hadd hshift p114689 (by decide) (L:=[(2,1),(3,1),(5,1),(3823,1)]) (by norm_num) (by simp [hW2,hW3,hW5,hW3823]) (by decide)
  exact ⟨hW65537, hW641, hW274177, hW2424833, hW45592577, hW319489, hW114689⟩

private lemma even_high_r_kills (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u : ℕ} (hwa : W (2 ^ a + 1) = a + 1)
    (hr4 : 4 ≤ r) (hu_odd : Odd u) (haru : a = 2 ^ r * u) :
    7 ≤ r ∧ r ∉ ({9, 10, 11, 12} : Finset ℕ) ∧
    ((2 ^ (2 ^ r) + 1).Prime → r.Prime ∧ Odd r ∧ ∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ 2 ^ r - 1 = p ^ k) := by
  obtain ⟨hW65537, hW641, hW274177, hW2424833, hW45592577, hW319489, hW114689⟩ :=
    high_r_w_fermat W hadd hW2 hshift
  have hr_not4 : r ≠ 4 := fun h => by
    subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_65537 hW65537 (by norm_num)
  have hr_not5 : r ≠ 5 := fun h => by
    subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_641 hW641 (by norm_num)
  have hr_not6 : r ≠ 6 := fun h => by
    subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_274177 hW274177 (by norm_num)
  have hr7 : 7 ≤ r := by omega
  have hr_not_9_12 : r ∉ ({9, 10, 11, 12} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_2424833 hW2424833 (by norm_num)
    · intro h; subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_45592577 hW45592577 (by norm_num)
    · intro h; subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_319489 hW319489 (by norm_num)
    · intro h; subst h; exact kill_fermat_r W hadd hW2 hshift hwa haru hu_odd (by norm_num) sqmod_114689 hW114689 (by norm_num)
  refine ⟨hr7, hr_not_9_12, ?_⟩
  intro hfp
  have hlt := two_pow_weight_lt_two_mul_of_dvd W hadd hW2 hshift hwa (d := 2 ^ (2 ^ r) + 1) (by
    rw [haru, pow_mul]
    simpa only [one_pow] using hu_odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ r)) 1)
  have hW_lb : 2 ^ r + 1 ≤ W (2 ^ (2 ^ r) + 1) := by
    have hF2 : 2 ^ (2 ^ r) + 1 ≠ 2 := by
      have : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
      have : 2 ^ 16 ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by decide) this
      omega
    have hF1 : 2 ^ (2 ^ r) + 1 + 1 = 2 * (2 ^ (2 ^ r - 1) + 1) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 2 ^ r = (2 ^ r - 1) + 1 := by omega
      conv_lhs => rw [h2, pow_succ']
      ring
    have hsub : W (2 ^ (2 ^ r) + 1) = 1 + W (2 ^ (2 ^ r - 1) + 1) := by
      rw [hshift _ hfp hF2, hF1, hadd 2 _ two_ne_zero (Nat.succ_ne_zero _), hW2]
    have hle_sub : 2 ^ (2 ^ r - 1) + 1 ≤ 2 ^ W (2 ^ (2 ^ r - 1) + 1) :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift _ (Nat.succ_ne_zero _)
    have hpow_lt : 2 ^ (2 ^ r - 1) < 2 ^ W (2 ^ (2 ^ r - 1) + 1) := by omega
    have hlt_exp : 2 ^ r - 1 < W (2 ^ (2 ^ r - 1) + 1) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hW_ub : W (2 ^ (2 ^ r) + 1) ≤ 2 ^ r + 1 := by
    by_contra hgt
    have hge : 2 ^ r + 2 ≤ W (2 ^ (2 ^ r) + 1) := by omega
    have hpow_ge : 2 ^ (2 ^ r + 2) ≤ 2 ^ W (2 ^ (2 ^ r) + 1) := pow_le_pow_right₀ (by decide) hge
    have hlt2 : 2 ^ (2 ^ r + 2) < 2 * (2 ^ (2 ^ r) + 1) := lt_of_le_of_lt hpow_ge hlt
    have hpow4 : 2 ^ (2 ^ r + 2) = 4 * 2 ^ (2 ^ r) := by
      rw [pow_add]; norm_num; ring
    rw [hpow4] at hlt2
    have hpow16 : 4 ≤ 2 ^ (2 ^ r) := by
      have : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
      have : 2 ^ 16 ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by decide) this
      omega
    omega
  have hwf : W (2 ^ (2 ^ r) + 1) = 2 ^ r + 1 := by omega
  exact fermat_prime_r_constraint W hadd hW2 hshift hr4 hfp hwf

end ExhaustElimination

/-- Main theorem reducing `OMA.R_Erdos1052_erdos_1052_R2_H2_R19.H1` to `H1`, `H2`, and `H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R19.H1 := by
  intro h1 h2 h3 W hadd hW2 hshift c hc hpow hbal
  let S1 := {a : ℕ | 9 ≤ a ∧ Odd a ∧ W (2 ^ a + 1) = a + 1 ∧
    (∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ a = p ^ k ∧
      p ∉ ({11, 13, 17, 19, 23, 29, 41, 47} : Finset ℕ)) ∧
    (∀ d : ℕ, d ∣ (2 ^ a + 1) / 3 → 2 * 2 ^ W d < 3 * d) ∧
    (∃! q : ℕ, q.Prime ∧ q % 8 = 3 ∧ q ∣ (2 ^ a + 1) / 3) ∧
    (∀ q : ℕ, q.Prime → q % 8 = 3 → ¬ q ^ 2 ∣ (2 ^ a + 1) / 3) ∧
    (∀ q : ℕ, q.Prime → q ∣ (2 ^ a + 1) / 3 → q % 8 = 1 ∨ q % 8 = 3) ∧
    (a % 6 = 5 → ¬ ((2 ^ a + 1) / 3).Prime) ∧
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
  let S2 := {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 1 ∧
    (∃ r u : ℕ, r ∈ ({1, 2, 3} : Finset ℕ) ∧ Odd u ∧ 3 ≤ u ∧ a = 2 ^ r * u ∧
      (∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ (2 ^ r) + 1) →
        2 ^ (2 ^ r) * 2 ^ W d < (2 ^ (2 ^ r) + 1) * d) ∧
      (r = 1 → ∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 23} : Finset ℕ), ¬ d ∣ u) ∧
      (r = 2 → ¬ 3 ∣ u ∧ ¬ 5 ∣ u ∧ ¬ 11 ∣ u) ∧
      (r = 3 → ¬ 3 ∣ u ∧ ¬ 7 ∣ u)) ∧
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
  let S3 := {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 1 ∧
    (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 * d) ∧
    (∃ r u : ℕ, 7 ≤ r ∧ r ∉ ({9, 10, 11, 12} : Finset ℕ) ∧ Odd u ∧ a = 2 ^ r * u ∧
      ((2 ^ (2 ^ r) + 1).Prime → r.Prime ∧ Odd r ∧
        ∃ p k : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 ≤ k ∧ 2 ^ r - 1 = p ^ k)) ∧
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
  have hf1 : S1.Finite := h1 W hadd hW2 hshift c hc hpow hbal
  have hf2 : S2.Finite := h2 W hadd hW2 hshift c hc hpow hbal
  have hf3 : S3.Finite := h3 W hadd hW2 hshift c hc hpow hbal
  refine (((hf1.union hf2).union hf3).union (Set.finite_Iic 8)).subset ?_
  intro a ha
  change 5 ≤ a ∧ ∃ S : Finset ℕ, _ at ha
  obtain ⟨ha5, S, hS4, hSIcc, hSp, heq⟩ := ha
  by_cases ha8 : a ≤ 8
  · exact Or.inr ha8
  have ha9 : 9 ≤ a := by omega
  have hwa := weight_two_pow_add_one_eq W hadd hW2 hshift c a hc (by omega) S hSp hbal heq
  rcases Nat.even_or_odd a with hev | hod
  · -- Even `a`: factor out `2 ^ r * u` via `a.factorization 2` and `ordCompl[2] a`
    let r := a.factorization 2
    let u := ordCompl[2] a
    have ha0 : a ≠ 0 := by omega
    have hr1 : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha0 hev.two_dvd
    have hu_odd : Odd u := by
      have h2nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ha0
      rw [Nat.dvd_iff_mod_eq_zero] at h2nd
      exact Nat.odd_iff.mpr (by omega)
    have haru : a = 2 ^ r * u := by
      change a = 2 ^ a.factorization 2 * ordCompl[2] a
      exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
    by_cases hr3 : r ≤ 3
    · have hr_mem : r ∈ ({1, 2, 3} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]; omega
      obtain ⟨hu3, hrat, hk1, hk2, hk3⟩ :=
        even_low_r_kills W hadd hW2 hshift ha9 hwa hr_mem hu_odd haru
      exact Or.inl (Or.inl (Or.inr ⟨ha9, hwa, ⟨r, u, hr_mem, hu_odd, hu3, haru, hrat, hk1, hk2, hk3⟩,
        S, hS4, hSIcc, hSp, heq⟩))
    · have hr4 : 4 ≤ r := by omega
      obtain ⟨hr7, hr_not, hferm⟩ :=
        even_high_r_kills W hadd hW2 hshift hwa hr4 hu_odd haru
      have hd_all : ∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 * d :=
        fun d hd => two_pow_weight_lt_two_mul_of_dvd W hadd hW2 hshift hwa hd
      exact Or.inl (Or.inr ⟨ha9, hwa, hd_all, ⟨r, u, hr7, hr_not, hu_odd, haru, hferm⟩,
        S, hS4, hSIcc, hSp, heq⟩)
  · -- Odd `a`
    obtain ⟨p, k, hp, hp5, hk1, heq_pk⟩ := odd_is_prime_pow W hadd hW2 hshift ha9 hod hwa
    obtain ⟨hp7, hp_not⟩ := odd_witness_a_kills W hadd hW2 hshift ha9 hod hwa hp hp5 hk1 heq_pk
    have h3_quot : ∀ d : ℕ, d ∣ (2 ^ a + 1) / 3 → 2 * 2 ^ W d < 3 * d := by
      have hW3 : W 3 = 2 := w_step W hadd hshift p3 (by decide) (L:=[(2,2)]) (by norm_num) (by simp [hW2]) (by decide)
      intro d hd
      simpa [hW3] using ratio_floor_of_dvd_quot W hadd hW2 hshift (m := 1) (one_dvd a)
        (by simpa using hod) (by simpa using hW3) hwa hd
    obtain ⟨huq, hnsq, hmod8⟩ := odd_unique_mod8_eq3_factor W hadd hW2 hshift ha9 hod hwa
    have hwag : a % 6 = 5 → ¬ ((2 ^ a + 1) / 3).Prime :=
      fun ha6 => wagstaff_mod6_eq5_impossible W hadd hW2 hshift (by omega) ha6 hwa
    exact Or.inl (Or.inl (Or.inl ⟨ha9, hod, hwa, ⟨p, k, hp, hp7, hk1, heq_pk, hp_not⟩,
      h3_quot, huq, hnsq, hmod8, hwag, S, hS4, hSIcc, hSp, heq⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R19_H1_R1
