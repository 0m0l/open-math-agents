import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2

-- Reduction OeisA245212.conjecture.R2.H2.R2.H2.R2.H1.R1:
-- Establishes the balance equation, parity obstruction (4th power when square;
-- some exponent ≡ 2 or 3 mod 4 and non-squarefree when non-square), and mod-p
-- congruence obstruction (forcing ω(m) ≥ 2), then splits on IsSquare m.

/-!
# OeisA245212.conjecture.R2.H2.R2.H2.R2.H1: parity, mod-p, and square split

For an odd composite `m > 1` satisfying `m * σ 0 m - σ 1 m = ∑ d ∈ m.properDivisors, d * d.divisors.card`:

1. `balance_eq`: `W m + σ 1 m = 2 * (m * σ 0 m)` where `W m = ∑ d ∈ m.divisors, d * d.divisors.card`.
2. Parity obstruction:
   - `fourth_power_of_isSquare`: if `IsSquare m`, every prime factor exponent is divisible by `4`,
     so `∃ k, k ^ 4 = m`.
   - `exists_exp_mod_four_two_or_three_of_not_isSquare`: if `¬ IsSquare m`, some prime factor has
     exponent `≡ 2` or `3 (mod 4)`, so in particular `¬ Squarefree m`.
3. Mod-`p` congruence obstruction (`mod_p_congr`): for every `p ∈ m.primeFactors`, letting
   `m' = m / p ^ (m.factorization p)`, we have `p ∣ W m' + σ 1 m'`.
   Consequently `two_le_card_primeFactors`: `2 ≤ m.primeFactors.card`.

We then split `OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2.H1` on `IsSquare m`.
-/

namespace OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma w_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    (∑ d ∈ (a * b).divisors, d * d.divisors.card) =
      (∑ d ∈ a.divisors, d * d.divisors.card) * (∑ d ∈ b.divisors, d * d.divisors.card) := by
  have hm : ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta).IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have happly : ∀ n : ℕ,
      ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta) n =
        ∑ d ∈ n.divisors, d * d.divisors.card := fun n => by
    rw [mul_zeta_apply]
    simp only [pmul_apply, id_apply, sigma_zero_apply]
  rw [← happly (a * b), ← happly a, ← happly b]
  exact hm.map_mul_of_coprime h

private lemma w_prime_pow {p e : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ e).divisors, d * d.divisors.card) =
      ∑ j ∈ range (e + 1), p ^ j * (j + 1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma w_prime_pow_mod_two {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (∑ d ∈ (p ^ e).divisors, d * d.divisors.card) % 2 = 1 ↔ e % 4 = 0 ∨ e % 4 = 1 := by
  rw [w_prime_pow hp]
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hpow : ∀ j : ℕ, p ^ j % 2 = 1 := fun j => by
    induction j with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  have hsum : (∑ j ∈ range (e + 1), p ^ j * (j + 1)) % 2 =
      (∑ j ∈ range (e + 1), (j + 1)) % 2 := by
    have hcongr : ∑ j ∈ range (e + 1), p ^ j * (j + 1) % 2 =
        ∑ j ∈ range (e + 1), (j + 1) % 2 :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.mul_mod, hpow j, one_mul, Nat.mod_mod]
    rw [Finset.sum_nat_mod, hcongr, ← Finset.sum_nat_mod]
  rw [hsum]
  have hmod_val : ∀ k : ℕ, (∑ j ∈ range (k + 1), (j + 1)) % 2 =
      if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      split_ifs <;> omega
  rw [hmod_val e]
  split_ifs with h <;> simp [h]

private lemma sigma_one_prime_pow_mod_two {p e : ℕ} (hp : p.Prime) (hodd : Odd p) :
    σ 1 (p ^ e) % 2 = 1 ↔ Even e := by
  rw [sigma_one_apply_prime_pow hp]
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hpow : ∀ j : ℕ, p ^ j % 2 = 1 := fun j => by
    induction j with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp2]
  have hsum : (∑ j ∈ range (e + 1), p ^ j) % 2 = (e + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    have hcongr : ∑ j ∈ range (e + 1), p ^ j % 2 = ∑ _j ∈ range (e + 1), 1 :=
      Finset.sum_congr rfl fun j _ => hpow j
    rw [hcongr]
    simp
  rw [hsum, Nat.even_iff]
  omega

private lemma w_prime_pow_mod_p {p e : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ e).divisors, d * d.divisors.card) % p = 1 % p := by
  rw [w_prime_pow hp, Finset.sum_range_succ', pow_zero, one_mul]
  have hdvd : p ∣ ∑ k ∈ range e, p ^ (k + 1) * (k + 1 + 1) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  simp

private lemma sigma_one_prime_pow_mod_p {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) % p = 1 % p := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
  have hdvd : p ∣ ∑ k ∈ range e, p ^ (k + 1) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    exact dvd_mul_left p _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  simp

private lemma balance_eq {m : ℕ} (hm : m ≠ 0)
    (heq : m * σ 0 m - σ 1 m = ∑ d ∈ m.properDivisors, d * d.divisors.card) :
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m = 2 * (m * σ 0 m) := by
  have hs : σ 1 m ≤ m * σ 0 m := by
    rw [sigma_one_apply, sigma_zero_apply]
    calc
      ∑ d ∈ m.divisors, d ≤ ∑ _d ∈ m.divisors, m := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_divisors hd)
      _ = m * m.divisors.card := by simp [mul_comm]
  have hsplit : (∑ d ∈ m.divisors, d * d.divisors.card) =
      m * σ 0 m + ∑ d ∈ m.properDivisors, d * d.divisors.card := by
    rw [← Nat.insert_self_properDivisors hm, sum_insert Nat.self_notMem_properDivisors,
      sigma_zero_apply]
  omega

private lemma prod_factorization_eq {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hm)

private lemma w_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
      ∏ p ∈ m.primeFactors, ∑ d ∈ (p ^ m.factorization p).divisors, d * d.divisors.card := by
  have hm_eq := prod_factorization_eq hm
  conv_lhs => rw [← hm_eq]
  have hcop : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ d ∈ (∏ p ∈ s, p ^ m.factorization p).divisors, d * d.divisors.card) =
        ∏ p ∈ s, ∑ d ∈ (p ^ m.factorization p).divisors, d * d.divisors.card := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hprimes
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpp : p.Prime := hprimes p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
      have hco : (p ^ m.factorization p).Coprime (∏ q ∈ s, q ^ m.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp : q.Prime := hsp q hq
        have hne : p ≠ q := fun he => hp (he ▸ hq)
        exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
      rw [w_mul_coprime hco, ih hsp]
  exact hcop m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma sigma_one_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
  have hm_eq := prod_factorization_eq hm
  conv_lhs => rw [← hm_eq]
  have hcop : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      σ 1 (∏ p ∈ s, p ^ m.factorization p) =
        ∏ p ∈ s, σ 1 (p ^ m.factorization p) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hprimes
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpp : p.Prime := hprimes p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
      have hco : (p ^ m.factorization p).Coprime (∏ q ∈ s, q ^ m.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp : q.Prime := hsp q hq
        have hne : p ≠ q := fun he => hp (he ▸ hq)
        exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
      rw [isMultiplicative_sigma.map_mul_of_coprime hco, ih hsp]
  exact hcop m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma odd_of_mem_primeFactors {m p : ℕ} (hodd : Odd m) (hp : p ∈ m.primeFactors) :
    Odd p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  refine hpp.eq_two_or_odd.resolve_left ?_ |> fun h => ⟨p / 2, by omega⟩
  intro h2
  subst h2
  exact hodd.not_two_dvd_nat hdvd

private lemma prod_mod_two_eq_one {s : Finset ℕ} {f : ℕ → ℕ} :
    (∏ i ∈ s, f i) % 2 = 1 ↔ ∀ i ∈ s, f i % 2 = 1 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod]
    constructor
    · intro h i hi
      rcases Nat.mod_two_eq_zero_or_one (f a) with h0 | h1
      · simp [h0] at h
      · rcases Nat.mod_two_eq_zero_or_one (∏ j ∈ s, f j) with h2 | h3
        · simp [h2] at h
        · rcases Finset.mem_insert.mp hi with rfl | hmem
          · exact h1
          · exact ih.mp h3 i hmem
    · intro h
      have h1 : f a % 2 = 1 := h a (Finset.mem_insert_self a s)
      have h2 : (∏ i ∈ s, f i) % 2 = 1 := ih.mpr fun i hi => h i (Finset.mem_insert_of_mem hi)
      simp [h1, h2]

private lemma fourth_power_of_isSquare {m : ℕ} (hodd : Odd m) (hm : 1 < m)
    (hbal : (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m = 2 * (m * σ 0 m))
    (hsq : IsSquare m) : ∃ k : ℕ, k ^ 4 = m := by
  have hm0 : m ≠ 0 := by omega
  have heven_all : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro p hp
    obtain ⟨k, hk⟩ := hsq
    have hk0 : k ≠ 0 := by
      intro h; subst h; simp at hk; omega
    have hfac : m.factorization p = 2 * k.factorization p := by
      rw [hk, Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
      ring
    exact ⟨k.factorization p, by omega⟩
  have hsig_odd : σ 1 m % 2 = 1 := by
    rw [sigma_one_eq_prod_primeFactors hm0, prod_mod_two_eq_one]
    intro p hp
    exact (sigma_one_prime_pow_mod_two (Nat.prime_of_mem_primeFactors hp)
      (odd_of_mem_primeFactors hodd hp)).mpr (heven_all p hp)
  have hw_odd : (∑ d ∈ m.divisors, d * d.divisors.card) % 2 = 1 := by omega
  rw [w_eq_prod_primeFactors hm0, prod_mod_two_eq_one] at hw_odd
  have hdiv4 : ∀ p ∈ m.primeFactors, 4 ∣ m.factorization p := by
    intro p hp
    have h1 := (w_prime_pow_mod_two (Nat.prime_of_mem_primeFactors hp)
      (odd_of_mem_primeFactors hodd hp)).mp (hw_odd p hp)
    obtain ⟨t, ht⟩ := heven_all p hp
    omega
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 4), ?_⟩
  rw [← Finset.prod_pow]
  have heq : (∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 4)) ^ 4) =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    exact Nat.div_mul_cancel (hdiv4 p hp)
  rw [heq, prod_factorization_eq hm0]

private lemma exists_exp_mod_four_two_or_three_of_not_isSquare {m : ℕ} (hodd : Odd m) (hm : 1 < m)
    (hbal : (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m = 2 * (m * σ 0 m))
    (hnsq : ¬ IsSquare m) :
    ∃ p ∈ m.primeFactors, m.factorization p % 4 = 2 ∨ m.factorization p % 4 = 3 := by
  have hm0 : m ≠ 0 := by omega
  have hnot_even : ¬ ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro hall
    apply hnsq
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    rw [← sq]
    have heq : (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ^ 2 =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul]
      congr 1
      obtain ⟨t, ht⟩ := hall p hp
      omega
    rw [heq, prod_factorization_eq hm0]
  have hsig_not_odd : σ 1 m % 2 ≠ 1 := by
    rw [sigma_one_eq_prod_primeFactors hm0, ne_eq, prod_mod_two_eq_one]
    intro hall
    apply hnot_even
    intro p hp
    exact (sigma_one_prime_pow_mod_two (Nat.prime_of_mem_primeFactors hp)
      (odd_of_mem_primeFactors hodd hp)).mp (hall p hp)
  have hw_not_odd : (∑ d ∈ m.divisors, d * d.divisors.card) % 2 ≠ 1 := by omega
  rw [w_eq_prod_primeFactors hm0, ne_eq, prod_mod_two_eq_one] at hw_not_odd
  push Not at hw_not_odd
  obtain ⟨p, hp, hne⟩ := hw_not_odd
  refine ⟨p, hp, ?_⟩
  have hiff := w_prime_pow_mod_two (e := m.factorization p) (Nat.prime_of_mem_primeFactors hp)
    (odd_of_mem_primeFactors hodd hp)
  by_contra hcon
  push Not at hcon
  have hmod01 : m.factorization p % 4 = 0 ∨ m.factorization p % 4 = 1 := by omega
  exact hne (hiff.mpr hmod01)

private lemma not_squarefree_of_exp_ge_two {m p : ℕ} (hp : p ∈ m.primeFactors)
    (he : 2 ≤ m.factorization p) : ¬ Squarefree m := by
  intro hsf
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p * p ∣ m := by
    have hpow : p ^ 2 ∣ p ^ m.factorization p := pow_dvd_pow p he
    have hpm : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    simpa [pow_two] using hpow.trans hpm
  have hunit : IsUnit p := hsf p hdvd
  exact hpp.ne_one (Nat.isUnit_iff.mp hunit)

private lemma mod_p_congr {m p : ℕ} (hm : 1 < m)
    (hbal : (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m = 2 * (m * σ 0 m))
    (hp : p ∈ m.primeFactors) :
    p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
      σ 1 (m / p ^ m.factorization p) := by
  have hm0 : m ≠ 0 := by omega
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e := m.factorization p
  set m' := m / p ^ e
  have hsplit : p ^ e * m' = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hcop : (p ^ e).Coprime m' := by
    refine (hpp.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hdvd
    have hmul : p ^ (e + 1) ∣ m := by
      rw [← hsplit, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ e) hdvd
    have hle := (hpp.pow_dvd_iff_le_factorization hm0).mp hmul
    omega
  have hpm : p ∣ 2 * (m * σ 0 m) := by
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpd _) 2
  have hlhs : p ∣ (∑ d ∈ (p ^ e).divisors, d * d.divisors.card) *
      (∑ d ∈ m'.divisors, d * d.divisors.card) + σ 1 (p ^ e) * σ 1 m' := by
    rw [← w_mul_coprime hcop, ← isMultiplicative_sigma.map_mul_of_coprime hcop, hsplit, hbal]
    exact hpm
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hlhs
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hpp.one_lt
  rw [Nat.add_mod,
    Nat.mul_mod (∑ d ∈ (p ^ e).divisors, d * d.divisors.card),
    Nat.mul_mod (σ 1 (p ^ e)),
    w_prime_pow_mod_p hpp, sigma_one_prime_pow_mod_p hpp, h1p, one_mul, one_mul,
    Nat.mod_mod, Nat.mod_mod] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr (by rwa [Nat.add_mod])

private lemma two_le_card_primeFactors {m : ℕ} (hodd : Odd m) (hm : 1 < m)
    (hbal : (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m = 2 * (m * σ 0 m)) :
    2 ≤ m.primeFactors.card := by
  have hpos : 0 < m.primeFactors.card := by
    refine Finset.card_pos.mpr ?_
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  by_contra hlt
  have h1 : m.primeFactors.card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hpm : p ∈ m.primeFactors := by rw [hp]; simp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpodd : Odd p := odd_of_mem_primeFactors hodd hpm
  have hdiv : p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
      σ 1 (m / p ^ m.factorization p) := mod_p_congr hm hbal hpm
  have hm_eq : m = p ^ m.factorization p := by
    have := prod_factorization_eq (by omega : m ≠ 0)
    rw [hp, Finset.prod_singleton] at this
    exact this.symm
  have hquot : m / p ^ m.factorization p = 1 := by
    nth_rw 1 [hm_eq]
    exact Nat.div_self (pow_pos hpp.pos _)
  rw [hquot] at hdiv
  norm_num [sigma_one_apply] at hdiv
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have hge : 2 ≤ p := hpp.two_le
  have hp2 : p = 2 := by omega
  subst hp2
  exact (by decide : ¬ Odd 2) hpodd

/-- Square odd composite cores satisfying all derived balance, 4th-power, ω ≥ 2, and mod-p constraints. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → ¬ m.Prime → IsSquare m →
    (∃ k : ℕ, k ^ 4 = m) →
    2 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors,
      p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
        σ 1 (m / p ^ m.factorization p)) →
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m ≠ 2 * (m * σ 0 m)

/-- Non-square odd composite cores satisfying all derived balance, parity, ω ≥ 2, and mod-p constraints. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → ¬ m.Prime → ¬ IsSquare m → ¬ Squarefree m →
    (∃ p ∈ m.primeFactors, m.factorization p % 4 = 2 ∨ m.factorization p % 4 = 3) →
    2 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors,
      p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
        σ 1 (m / p ^ m.factorization p)) →
    (∑ d ∈ m.divisors, d * d.divisors.card) + σ 1 m ≠ 2 * (m * σ 0 m)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 m hodd hm hcomp heq
  have hbal := balance_eq (by omega : m ≠ 0) heq
  have hcard := two_le_card_primeFactors hodd hm hbal
  have hmod : ∀ p ∈ m.primeFactors,
      p ∣ (∑ d ∈ (m / p ^ m.factorization p).divisors, d * d.divisors.card) +
        σ 1 (m / p ^ m.factorization p) :=
    fun _ hp => mod_p_congr hm hbal hp
  by_cases hsq : IsSquare m
  · exact h1 m hodd hm hcomp hsq (fourth_power_of_isSquare hodd hm hbal hsq) hcard hmod hbal
  · have hex := exists_exp_mod_four_two_or_three_of_not_isSquare hodd hm hbal hsq
    obtain ⟨p, hp, hmod4⟩ := hex
    have hnsf : ¬ Squarefree m := not_squarefree_of_exp_ge_two hp (by omega)
    exact h2 m hodd hm hcomp hsq hnsf ⟨p, hp, hmod4⟩ hcard hmod hbal

end OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1
