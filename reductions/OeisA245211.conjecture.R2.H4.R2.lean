import OMAReductions.R_OeisA245211_conjecture_R2
import Mathlib

/-!
# A245211, step `OeisA245211.conjecture.R2.H4`: the defect identity and the prime lower bound

`a n = ∑ d ∈ n.properDivisors, d * τ(d)` (`OeisA245211.a`) and Křížek's conjecture is
`a n = n ↔ n = 21`. This file reduces `H4` (`∀ n, 0 < n → ¬ Squarefree n → a n ≠ n`) to the three
surviving sub-cases `H1, H2, H3` and proves everything else outright.

The engine is the *defect identity*.  Write `T n = ∑ d ∈ n.divisors, d * τ(d)` (`τ d = τ(d)`), so
`T n = a n + n * τ n`; `T` is multiplicative and `T (p^e) = S_e(p) = ∑_{j ≤ e} (j+1) p^j`.  For
`n ≠ 0` and every prime `p ∣ n` the local factor splits as
`S_{e}(p) = (e+1) p^e + R_e(p)` with `R_e(p) = ∑_{j < e} (j+1) p^j ≥ e p^{e-1}`, and

  `T n = n * τ n * ∏_{p | n} (1 + R_{e_p}(p) / ((e_p+1) p^{e_p}))`.

At a fixed point `T n = n (τ n + 1)`, so `∏ (1 + x_p) = 1 + 1/τ n` with `x_p ≥ 0`, and since
`∏(1+x) ≥ 1 + Σx` and `x_p ≥ 1/(2p)` this forces `Σ_{p|n} 1/(2p) ≤ 1/τ n`; integrated, the local
inequality `(2p+1)(e+1)p^e ≤ 2p S_e(p)` gives

  `2 p ≥ τ n`  for every prime factor `p` of every fixed point.

Hence `p ≥ 3 * 2^(ω n - 2)` for a non-squarefree fixed point with `ω n ≥ 2`, which is exactly the
cutoff carried by `H2` (ω = 3: `p ≥ 6`) and `H3` (ω ≥ 4).  The complementary cases are proved here
without hypotheses:

* `n = 1` and `n = 21` are squarefree, so `¬ Squarefree n` excludes them;
* no even `n` is a fixed point (`a 2 = 1 ≠ 2`, and `n < a n` for even `n ≥ 4`);
* no prime power is a fixed point (`a (p^k) ≡ 1 (mod p)` while `p^k ≡ 0`);
* `ω n = 2` is `H1`;
* `ω n = 3` with a prime factor `< 6` is impossible by `prime_ge_of_nonsqfree`;
* `ω n ≥ 4` with a prime factor `< 3 * 2^(ω n - 2)` is impossible by the same lemma.

Credit: the even/prime-power lemmas are ported from the earlier A245211 team's kernel-checked file
`a245211_audit/FINAL13.lean` (`a_prime_pow_ne`, `evenpp_a_gt_of_even`, `a_odd_of_fixed`); the
defect identity, `prime_le_tau` and `prime_ge_of_nonsqfree` are new in this file.
-/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2

/-! ## The engine -/



/-- `τ (p^j) = j+1`. -/
theorem card_divisors_prime_pow (p j : ℕ) (hp : p.Prime) : (p ^ j).divisors.card = j + 1 := by
  rw [Nat.divisors_prime_pow hp j, Finset.card_map, Finset.card_range]

/-- The divisor sum at a prime power. -/
theorem prime_pow_formula (p k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p ^ k).divisors, d * d.divisors.card) =
      ∑ j ∈ Finset.range (k+1), p^j * (j+1) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [card_divisors_prime_pow p j hp]

/-- **The product formula**: for `n ≠ 0`,
`∑_{d ∣ n} d·τ(d) = ∏_{p ∣ n} ∑_{j ≤ v_p(n)} p^j (j+1)`. -/
theorem prod_formula {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ p ∈ n.primeFactors, (∑ j ∈ Finset.range (n.factorization p + 1), p^j * (j+1)) := by
  classical
  let g : ArithmeticFunction ℕ := ⟨fun n => n * n.divisors.card, by rw [Nat.zero_mul]⟩
  have hgm : g.IsMultiplicative := by
    refine ⟨rfl, ?_⟩
    intro m k h
    show m * k * (m * k).divisors.card = m * m.divisors.card * (k * k.divisors.card)
    rw [Nat.Coprime.card_divisors_mul h]
    ring
  have hmult : (ArithmeticFunction.zeta * g).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.mul hgm
  have hL : (ArithmeticFunction.zeta * g) n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    rw [ArithmeticFunction.zeta_mul_apply]
    simp only [g, ArithmeticFunction.coe_mk]
  rw [← hL, hmult.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h1 : (ArithmeticFunction.zeta * g) (p ^ n.factorization p) =
      ∑ d ∈ (p ^ n.factorization p).divisors, d * d.divisors.card := by
    rw [ArithmeticFunction.zeta_mul_apply]
    simp only [g, ArithmeticFunction.coe_mk]
  rw [h1, prime_pow_formula p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)]

/-- `τ n = ∏_{p | n} (v_p(n) + 1)`. -/
theorem card_divisors_prod {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  Nat.card_divisors hn

/-- `n * τ n = ∏_{p | n} (v_p(n) + 1) * p^{v_p(n)}`. -/
theorem nt_prod {n : ℕ} (hn : n ≠ 0) :
    n * n.divisors.card =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1) * p ^ (n.factorization p)) := by
  have h1 : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn).symm
  have h2 : (∏ p ∈ n.primeFactors, (n.factorization p + 1)) = n.divisors.card :=
    (card_divisors_prod hn).symm
  rw [Finset.prod_mul_distrib, h2, h1, Nat.mul_comm]

/-- Splitting the divisor sum at `d = n`. -/
theorem sum_all_eq (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, d * d.divisors.card) = OeisA245211.a n + n * n.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
  rw [Finset.sum_insert Nat.self_notMem_properDivisors]
  exact Nat.add_comm _ _

/-- The `j = e` term. -/
theorem top_term_le (e p : ℕ) : (e+1) * p^e ≤ ∑ j ∈ Finset.range (e+1), p^j * (j+1) := by
  have := Finset.single_le_sum (f := fun j => p^j * (j+1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega) : e ∈ Finset.range (e+1))
  simpa [mul_comm] using this

/-- The `j = e` and `j = e-1` terms (`e ≥ 1`). -/
theorem two_terms_le (e p : ℕ) (he : 1 ≤ e) :
    p^e * (e+1) + p^(e-1) * e ≤ ∑ j ∈ Finset.range (e+1), p^j * (j+1) := by
  have hsub : ({e, e-1} : Finset ℕ) ⊆ Finset.range (e+1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hne : e ∉ ({e-1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _) (f := fun j => p^j * (j+1))
  rw [Finset.sum_insert hne, Finset.sum_singleton, Nat.sub_add_cancel he] at hsum2
  exact hsum2

/-- The local factor beats `1 + 1/(2p)`. -/
theorem key_factor (e p : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) :
    (2*p+1) * ((e+1) * p^e) ≤ 2*p * (∑ j ∈ Finset.range (e+1), p^j * (j+1)) := by
  have hsum := two_terms_le e p he
  have hpe : p^(e-1) * p = p^e := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  have hmul := Nat.mul_le_mul_left (2*p) hsum
  rw [Nat.mul_add] at hmul
  have hE : (e+1) ≤ 2*e := by omega
  have hA : 0 < p^e := pow_pos (by omega) e
  nlinarith [hmul, hpe, Nat.mul_le_mul_left (p^e) hE, hA]

/-- **The prime lower bound.**  At a fixed point, `τ n ≤ 2 p` for every prime factor `p`. -/
theorem prime_le_tau {n : ℕ} (hn : 0 < n) (hfix : OeisA245211.a n = n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : n.divisors.card ≤ 2 * p := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≤ p := hpP.two_le
  have hmem : p ∈ (n.factorization).support := by rwa [Nat.support_factorization]
  have he1 : 1 ≤ n.factorization p :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  set s := n.primeFactors with hs
  set F : ℕ → ℕ := fun q => (n.factorization q + 1) * q ^ (n.factorization q) with hF
  set G : ℕ → ℕ := fun q => (∑ j ∈ Finset.range (n.factorization q + 1), q^j * (j+1)) with hG
  have hFG : ∀ q ∈ s, F q ≤ G q := by
    intro q _
    exact top_term_le (n.factorization q) q
  have hpF : (2*p+1) * F p ≤ 2*p * G p := by
    rw [hF, hG]
    exact key_factor (n.factorization p) p hp2 he1
  have hA : (∑ d ∈ n.divisors, d * d.divisors.card) = G p * ∏ q ∈ s.erase p, G q := by
    rw [prod_formula hn0, hG, Finset.mul_prod_erase s G hp]
  have hB : n * n.divisors.card = F p * ∏ q ∈ s.erase p, F q := by
    rw [nt_prod hn0, hF, Finset.mul_prod_erase s F hp]
  have hkey : (2*p+1) * (n * n.divisors.card) ≤ 2*p * (∑ d ∈ n.divisors, d * d.divisors.card) := by
    rw [hB, hA]
    calc (2*p+1) * (F p * ∏ q ∈ s.erase p, F q)
        = ((2*p+1) * F p) * ∏ q ∈ s.erase p, F q := by ring
      _ ≤ (2*p * G p) * ∏ q ∈ s.erase p, F q := Nat.mul_le_mul_right _ hpF
      _ ≤ (2*p * G p) * ∏ q ∈ s.erase p, G q := by
          apply Nat.mul_le_mul_left
          exact Finset.prod_le_prod' fun q hq => hFG q (Finset.mem_of_mem_erase hq)
      _ = 2*p * (G p * ∏ q ∈ s.erase p, G q) := by ring
  have hTfix : (∑ d ∈ n.divisors, d * d.divisors.card) = n * (n.divisors.card + 1) := by
    rw [sum_all_eq n hn, hfix]
    ring
  rw [hTfix] at hkey
  have h3 : n * ((2*p+1) * n.divisors.card) ≤ n * (2*p * (n.divisors.card + 1)) := by
    calc n * ((2*p+1) * n.divisors.card) = (2*p+1) * (n * n.divisors.card) := by ring
      _ ≤ 2*p * (n * (n.divisors.card + 1)) := hkey
      _ = n * (2*p * (n.divisors.card + 1)) := by ring
  have h4 : (2*p+1) * n.divisors.card ≤ 2*p * (n.divisors.card + 1) :=
    Nat.le_of_mul_le_mul_left h3 hn
  nlinarith [h4]

/-- `τ n ≥ 2^{ω n}`. -/
theorem pow_card_le_tau {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [card_divisors_prod hn]
  calc 2 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hmem : p ∈ (n.factorization).support := by rwa [Nat.support_factorization]
        have hz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
        omega

/-- For a non-squarefree `n > 0`, `τ n ≥ 3 * 2^(ω n - 1)`. -/
theorem three_pow_le_tau {n : ℕ} (hn : 0 < n) (hns : ¬ Squarefree n) :
    3 * 2 ^ (n.primeFactors.card - 1) ≤ n.divisors.card := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hns' : ∃ q, 1 < n.factorization q := by
    by_contra hc
    push Not at hc
    exact hns ((Nat.squarefree_iff_factorization_le_one hn0).mpr hc)
  obtain ⟨p, hpe⟩ := hns'
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  set s := n.primeFactors with hs
  have hcard : (s.erase p).card = s.card - 1 := Finset.card_erase_of_mem hp
  have hsplit : n.divisors.card
      = (n.factorization p + 1) * ∏ q ∈ s.erase p, (n.factorization q + 1) := by
    rw [card_divisors_prod hn0, ← hs, Finset.mul_prod_erase s (fun q => n.factorization q + 1) hp]
  have hge : 2 ^ (s.erase p).card ≤ ∏ q ∈ s.erase p, (n.factorization q + 1) := by
    have h2 : ∀ q ∈ s.erase p, (2:ℕ) ≤ n.factorization q + 1 := by
      intro q hq
      have hq' : q ∈ s := Finset.mem_of_mem_erase hq
      have hm : q ∈ (n.factorization).support := by rwa [Nat.support_factorization]
      have hz : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hm
      omega
    calc 2 ^ (s.erase p).card = ∏ q ∈ s.erase p, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ s.erase p, (n.factorization q + 1) := Finset.prod_le_prod' h2
  have hbig : 3 ≤ n.factorization p + 1 := by omega
  calc 3 * 2 ^ (n.primeFactors.card - 1) = 3 * 2 ^ (s.erase p).card := by rw [hcard]
    _ ≤ (n.factorization p + 1) * 2 ^ (s.erase p).card := Nat.mul_le_mul_right _ hbig
    _ ≤ (n.factorization p + 1) * ∏ q ∈ s.erase p, (n.factorization q + 1) :=
        Nat.mul_le_mul_left _ hge
    _ = n.divisors.card := hsplit.symm

/-- **Corollary for the reduction.**  A non-squarefree fixed point with at least two distinct
prime factors has every prime factor `p ≥ 3 * 2^(ω n - 2)` (so `ω n = 3` forces `p ≥ 6`, i.e.
`p ≥ 7` for an odd prime, and `ω n = 4` forces `p ≥ 13`). -/
theorem prime_ge_of_nonsqfree {n : ℕ} (hn : 0 < n) (hns : ¬ Squarefree n)
    (hfix : OeisA245211.a n = n) (hk : 2 ≤ n.primeFactors.card)
    {p : ℕ} (hp : p ∈ n.primeFactors) : 3 * 2 ^ (n.primeFactors.card - 2) ≤ p := by
  have h1 : 3 * 2 ^ (n.primeFactors.card - 1) ≤ n.divisors.card := three_pow_le_tau hn hns
  have h2 : n.divisors.card ≤ 2 * p := prime_le_tau hn hfix hp
  have hsplit : 2 ^ (n.primeFactors.card - 1) = 2 * 2 ^ (n.primeFactors.card - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have h1' : 3 * (2 * 2 ^ (n.primeFactors.card - 2)) ≤ n.divisors.card := by
    rw [← hsplit]
    exact h1
  have : 2 * (3 * 2 ^ (n.primeFactors.card - 2)) ≤ 2 * p := by
    calc 2 * (3 * 2 ^ (n.primeFactors.card - 2)) = 3 * (2 * 2 ^ (n.primeFactors.card - 2)) := by ring
      _ ≤ n.divisors.card := h1'
      _ ≤ 2 * p := h2
  exact Nat.le_of_mul_le_mul_left this (by norm_num)


/-! ## No even number and no prime power is a fixed point -/



theorem evenpp_card_divisors_prime_pow (p j : ℕ) (hp : p.Prime) :
    (p ^ j).divisors.card = j + 1 := by
  rw [Nat.divisors_prime_pow hp j, Finset.card_map, Finset.card_range]

/-- The proper divisors of `p ^ k` are exactly `p ^ j`, `j < k`. -/
theorem evenpp_properDivisors_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p ^ k).properDivisors = (Finset.range k).image (p ^ ·) := by
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hdvd, hlt⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    refine ⟨j, ?_, rfl⟩
    by_contra hjk
    exact absurd hlt (not_lt.mpr (Nat.pow_le_pow_right hp.one_le (by omega)))
  · rintro ⟨j, hj, rfl⟩
    exact ⟨pow_dvd_pow p (le_of_lt hj), Nat.pow_lt_pow_right hp.one_lt hj⟩

/-- `a` at a prime power: `a (p ^ k) = ∑_{j<k} (j+1) p^j`. -/
theorem evenpp_a_prime_pow (p k : ℕ) (hp : p.Prime) :
    a (p ^ k) = ∑ j ∈ Finset.range k, (j + 1) * p ^ j := by
  rw [a, evenpp_properDivisors_prime_pow p k hp, Finset.sum_image]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [evenpp_card_divisors_prime_pow p j hp]; ring
  · intro x _ y _ hxy
    exact Nat.pow_right_injective hp.two_le hxy

/-- `a (p ^ (k+1)) = 1 + p * m` for an explicit `m`: the `j = 0` term is `1` and every other
term is divisible by `p`. -/
theorem evenpp_a_prime_pow_one_add_mul (p k : ℕ) (hp : p.Prime) :
    ∃ m, a (p ^ (k + 1)) = 1 + p * m := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [evenpp_a_prime_pow p 1 hp]
    norm_num
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (n + 2) * p ^ n, ?_⟩
    rw [evenpp_a_prime_pow p (n + 2) hp, Finset.sum_range_succ,
      ← evenpp_a_prime_pow p (n + 1) hp, hm]
    have hpow : p ^ (n + 1) = p * p ^ n := by rw [pow_succ]; ring
    rw [hpow]
    ring

/-- No prime power `p ^ k` with `k ≥ 1` is a fixed point of `a`. -/
theorem a_prime_pow_ne : ∀ p k : ℕ, p.Prime → 0 < k → a (p ^ k) ≠ p ^ k := by
  intro p k hp hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := evenpp_a_prime_pow_one_add_mul p k' hp
  intro h
  have h1 : (1 + p * m) % p = 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
  have h2 : p ^ (k' + 1) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
  have heq : 1 + p * m = p ^ (k' + 1) := by rw [← hm]; exact h
  have hcon := congrArg (fun t => t % p) heq
  rw [h1, h2] at hcon
  omega

/- ### Even `n > 2` is never a fixed point

If `n = 2 * m` with `m > 1`, then `1` and `m = n / 2` are distinct proper divisors of `n`, so
`a n ≥ 1 * τ 1 + m * τ m = 1 + m * τ m ≥ 1 + 2 m = n + 1 > n`
using `τ m ≥ 2` for `m > 1`. The remaining even case is `n = 2`, where `a 2 = 1 ≠ 2`. -/

/-- If `d ≠ 0, 1` then `d` has at least the two divisors `1` and `d`, so `τ d ≥ 2`. -/
theorem evenpp_two_le_card_divisors {d : ℕ} (h0 : d ≠ 0) (h1 : d ≠ 1) :
    2 ≤ d.divisors.card := by
  have hone : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr h0
  have hne : d.divisors.card ≠ 1 := fun hc => h1 ((Nat.divisors_card_eq_one_iff d).mp hc)
  have hpos : 0 < d.divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
  omega

/-- `a 2 = 1`: the only proper divisor of `2` is `1`, and `τ 1 = 1`. -/
theorem evenpp_a_two : a 2 = 1 := by
  have h := evenpp_a_prime_pow 2 1 Nat.prime_two
  simpa using h

/-- For even `n ≥ 4`, `n < a n`. -/
theorem evenpp_a_gt_of_even (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) (h4 : 4 ≤ n) :
    n < a n := by
  have hdvd : n / 2 ∣ n := Nat.div_dvd_of_dvd he
  have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
  have hmem : n / 2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hmem1 : 1 ∈ n.properDivisors := (Nat.one_mem_properDivisors_iff_one_lt).mpr (by omega)
  have hd0 : n / 2 ≠ 0 := by
    have := Nat.div_mul_cancel he
    omega
  have hd1 : n / 2 ≠ 1 := by
    have := Nat.div_mul_cancel he
    omega
  have hne1 : (1 : ℕ) ≠ n / 2 := by omega
  have hsub : ({1, n / 2} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le (x * x.divisors.card))
  rw [show (∑ x ∈ ({1, n / 2} : Finset ℕ), x * x.divisors.card)
      = 1 + (n / 2) * (n / 2).divisors.card by
    rw [sum_insert (by simp [hne1]), sum_singleton]
    simp] at hsum
  have h2 : 2 ≤ (n / 2).divisors.card := evenpp_two_le_card_divisors hd0 hd1
  have hle : 2 * (n / 2) ≤ (n / 2) * (n / 2).divisors.card := by
    calc 2 * (n / 2) = (n / 2) * 2 := by ring
      _ ≤ (n / 2) * (n / 2).divisors.card := Nat.mul_le_mul_left _ h2
  have hx : 2 * (n / 2) = n := by
    have := Nat.div_mul_cancel he
    omega
  unfold a
  omega

/-- A fixed point of `a` is either `21` or odd. -/
theorem a_odd_of_fixed : ∀ n : ℕ, 0 < n → a n = n → n = 21 ∨ Odd n := by
  intro n hn ha
  by_cases ho : Odd n
  · exact Or.inr ho
  · have he : Even n := Nat.not_odd_iff_even.mp ho
    have h2 : 2 ∣ n := he.two_dvd
    have h4 : 4 ≤ n := by
      by_contra hc
      have hlt : n < 4 := by omega
      have hn2 : n = 2 := by omega
      subst hn2
      have ha2 : a 2 = 1 := evenpp_a_two
      omega
    have hgt : n < a n := evenpp_a_gt_of_even n hn h2 h4
    omega


/-! ## The three surviving sub-cases and the reduction -/

/-- Hypothesis 1: two distinct prime factors and not squarefree. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card = 2 → ¬ Squarefree n → OeisA245211.a n ≠ n

/-- Hypothesis 2: three distinct prime factors, not squarefree, all prime factors at least 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card = 3 → ¬ Squarefree n →
    (∀ p : ℕ, p ∈ n.primeFactors → 6 ≤ p) → OeisA245211.a n ≠ n

/-- Hypothesis 3: at least four distinct prime factors, not squarefree, all prime factors at
least `3 * 2 ^ (ω n - 2)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ≤ n.primeFactors.card → ¬ Squarefree n →
    (∀ p : ℕ, p ∈ n.primeFactors → 3 * 2 ^ (n.primeFactors.card - 2) ≤ p) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_OeisA245211_conjecture_R2.H4 := by
  intro h1 h2 h3 n hn hns hfix
  have hn0 : n ≠ 0 := hn.ne'
  rcases a_odd_of_fixed n hn hfix with h21 | hodd
  · subst h21
    exact hns (by decide +kernel)
  rcases lt_or_ge n.primeFactors.card 2 with hk | hk
  · have hk0 : n.primeFactors.card ≠ 0 := by
      intro h0
      have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      have : n = 1 := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0, hpf]
        simp
      subst this
      exact hns (by simp)
    have hk1 : n.primeFactors.card = 1 := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hk1
    have hp : p ∈ n.primeFactors := by rw [hp_eq]; simp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hmem : p ∈ (n.factorization).support := by rwa [Nat.support_factorization]
    have hpos : 0 < n.factorization p := by
      have := Finsupp.mem_support_iff.mp hmem
      omega
    have hn_eq : n = p ^ n.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
      rw [hp_eq]
      simp
    refine a_prime_pow_ne p (n.factorization p) hpP hpos ?_
    rw [← hn_eq]
    exact hfix
  by_cases hk2 : n.primeFactors.card = 2
  · exact h1 n hn hk2 hns hfix
  by_cases hk3 : n.primeFactors.card = 3
  · by_cases hsmall : ∃ p ∈ n.primeFactors, p < 6
    · obtain ⟨p, hp, hlt⟩ := hsmall
      have hge := prime_ge_of_nonsqfree hn hns hfix (by omega) hp
      rw [hk3] at hge
      simp only [Nat.reduceSubDiff, pow_one, Nat.reduceMul] at hge
      omega
    · push Not at hsmall
      exact h2 n hn hk3 hns hsmall hfix
  · by_cases hsmall : ∃ p ∈ n.primeFactors, p < 3 * 2 ^ (n.primeFactors.card - 2)
    · obtain ⟨p, hp, hlt⟩ := hsmall
      have hge := prime_ge_of_nonsqfree hn hns hfix (by omega) hp
      omega
    · push Not at hsmall
      exact h3 n hn (by omega) hns hsmall hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R2
