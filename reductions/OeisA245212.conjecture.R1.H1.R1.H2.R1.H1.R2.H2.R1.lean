import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1
-- of OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.
-- Adds:
--  1. Parity obstruction (splitting on IsSquare n into 4th powers vs
--     ∃ p ∈ n.primeFactors, n.factorization p % 4 ∈ {2, 3}),
--  2. Mod-p congruence obstruction: ∀ p ∈ n.primeFactors, p ∣ F(n / p^{v_p(n)}) + σ 1 (n / p^{v_p(n)}),
--  3. Stronger totient-divisor bound: 2 * σ 0 n * n.totient < (σ 0 n + 1) * n.

/-!
Writing `F(n) = ∑_{d ∣ n} d * σ 0 d`, `S(n) = σ 1 n`, and `T(n) = n * σ 0 n`,
the equality `OeisA245212.a n = (σ 1 n : ℤ)` is equivalent to `2 * T(n) = F(n) + S(n)`.

1. **Parity obstruction** (for odd `n`):
   * `S(p^e) = ∑_{j=0}^e p^j ≡ e + 1 (mod 2)`, so `Odd (S n) ↔ IsSquare n`.
   * `F(p^e) = ∑_{j=0}^e (j + 1) p^j ≡ ∑_{j=0}^e (j + 1) (mod 2)`, which is odd iff
     `e % 4 = 0 ∨ e % 4 = 1`.
   * Since `2 * T(n)` is even, `Odd (F n) ↔ Odd (S n)`. Thus:
     - If `IsSquare n`, every `v_p(n)` is even and `≡ 0, 1 (mod 4)`, so `4 ∣ v_p(n)` and `∃ k, k ^ 4 = n`.
     - If `¬ IsSquare n`, `F n` is even, so some `p ∈ n.primeFactors` has `v_p(n) % 4 = 2 ∨ v_p(n) % 4 = 3`.
2. **Mod-`p` congruence obstruction**: for every prime `p ∈ n.primeFactors`, writing `n = p^e * m'`
   with `p ∤ m'`, we have `F(p^e) ≡ 1 (mod p)`, `S(p^e) ≡ 1 (mod p)`, and `p ∣ 2 * T(n)`,
   hence `p ∣ F(m') + S(m')`.
3. **Stronger totient-divisor bound**: for `n > 1`, `F(n) < σ 0 n * σ 1 n` and
   `σ 1 n * φ(n) ≤ n^2`, giving `2 * σ 0 n * n.totient < (σ 0 n + 1) * n`.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1

open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma prod_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma a_eq_sigma_iff (n : ℕ) (hn : 0 < n) :
    OeisA245212.a n = (σ 1 n : ℤ) ↔
      2 * (n * σ 0 n) = (∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
  have hsplit : ∑ d ∈ n.divisors, d * σ 0 d =
      (∑ d ∈ n.properDivisors, d * σ 0 d) + n * σ 0 n := by
    rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, add_comm]
  have ha : OeisA245212.a n =
      (2 * (n * σ 0 n) : ℤ) - (∑ d ∈ n.divisors, d * σ 0 d : ℕ) := by
    unfold OeisA245212.a
    have hcard : ∀ d : ℕ, d.divisors.card = σ 0 d := fun d => by
      simp [ArithmeticFunction.sigma_zero_apply]
    simp_rw [hcard]
    rw [hsplit]
    push_cast
    ring
  rw [ha]
  constructor <;> intro h <;> omega

private lemma dtau_mul {m n : ℕ} (hcop : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * σ 0 d) =
      (∑ d ∈ m.divisors, d * σ 0 d) * (∑ d ∈ n.divisors, d * σ 0 d) := by
  have hmul_σ0 : ∀ a b : ℕ, a.Coprime b → σ 0 (a * b) = σ 0 a * σ 0 b := fun a b hab =>
    (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hab
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun d _ => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ m * n := (Nat.mem_divisors.mp hd).1
    have hmn : m * n ≠ 0 := (Nat.mem_divisors.mp hd).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, left_ne_zero_of_mul hmn⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, right_ne_zero_of_mul hmn⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop |>.mpr (Nat.mem_divisors.mp hd₁).1
    have h2 := Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop |>.mpr (Nat.mem_divisors.mp hd₂).1
    simp only [Prod.mk.injEq] at heq
    rw [← h1, ← h2, heq.1, heq.2]
  · intro ⟨a, b⟩ hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have ha_dvd := (Nat.mem_divisors.mp ha).1
    have hb_dvd := (Nat.mem_divisors.mp hb).1
    have hm0 := (Nat.mem_divisors.mp ha).2
    have hn0 := (Nat.mem_divisors.mp hb).2
    have hab_cop : a.Coprime b := (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
    refine ⟨a * b, Nat.mem_divisors.mpr ⟨mul_dvd_mul ha_dvd hb_dvd, mul_ne_zero hm0 hn0⟩, ?_⟩
    ext
    · calc Nat.gcd (a * b) m
          = Nat.gcd (b * a) m := by rw [mul_comm]
        _ = Nat.gcd a m := by
            have hbm : b.Coprime m := hcop.symm.coprime_dvd_left hb_dvd
            exact hbm.gcd_mul_left_cancel a
        _ = a := Nat.gcd_eq_left ha_dvd
    · calc Nat.gcd (a * b) n
          = Nat.gcd b n := by
            have han : a.Coprime n := hcop.coprime_dvd_left ha_dvd
            exact han.gcd_mul_left_cancel b
        _ = b := Nat.gcd_eq_left hb_dvd
  · intro d hd
    have hd_dvd : d ∣ m * n := (Nat.mem_divisors.mp hd).1
    have heq : Nat.gcd d m * Nat.gcd d n = d :=
      Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop |>.mpr hd_dvd
    have hcd : (Nat.gcd d m).Coprime (Nat.gcd d n) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
    calc d * σ 0 d
        = (Nat.gcd d m * Nat.gcd d n) * σ 0 (Nat.gcd d m * Nat.gcd d n) := by rw [heq]
      _ = (Nat.gcd d m * Nat.gcd d n) * (σ 0 (Nat.gcd d m) * σ 0 (Nat.gcd d n)) := by
          rw [hmul_σ0 _ _ hcd]
      _ = (Nat.gcd d m * σ 0 (Nat.gcd d m)) * (Nat.gcd d n * σ 0 (Nat.gcd d n)) := by ring

private lemma dtau_prime_pow (p : ℕ) (hp : p.Prime) (e : ℕ) :
    (∑ d ∈ (p ^ e).divisors, d * σ 0 d) = ∑ j ∈ range (e + 1), p ^ j * (j + 1) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow hp]

private lemma sigma_one_odd_iff_even_exp {n : ℕ} (ho : Odd n) :
    Odd (σ 1 n) ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  have hn0 : n ≠ 0 := by intro h; subst h; simp at ho
  have hprod : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        σ 1 (∏ p ∈ s, p ^ n.factorization p) = ∏ p ∈ s, σ 1 (p ^ n.factorization p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        have ha_prime : a.Prime := hs a (Finset.mem_cons_self a s)
        have hcop : (a ^ n.factorization a).Coprime (∏ p ∈ s, p ^ n.factorization p) := by
          apply Nat.Coprime.prod_right
          intro b hb
          have hb_prime : b.Prime := hs b (Finset.mem_cons_of_mem hb)
          have hne : a ≠ b := fun h => ha (h ▸ hb)
          exact ((Nat.coprime_primes ha_prime hb_prime).mpr hne).pow _ _
        rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
          ih (fun p hp => hs p (Finset.mem_cons_of_mem hp))]
    conv_lhs => rw [← prod_factorization_eq hn0]
    exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hprod]
  rw [Nat.odd_iff]
  have hmod2 : ∀ p ∈ n.primeFactors,
      σ 1 (p ^ n.factorization p) % 2 = (n.factorization p + 1) % 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      have h2 := hpp.odd_of_ne_two (by
        intro h2; subst h2
        exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
      exact Nat.odd_iff.mp h2
    rw [ArithmeticFunction.sigma_apply_prime_pow hpp]
    have hsum : (∑ j ∈ range (n.factorization p + 1), p ^ j) % 2 =
        (∑ j ∈ range (n.factorization p + 1), 1) % 2 := by
      rw [Finset.sum_nat_mod]
      symm
      rw [Finset.sum_nat_mod]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.pow_mod, hp_odd, one_pow]
    simpa [mul_one, Finset.sum_const, Finset.card_range] using hsum
  have hprod_odd : (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) % 2 = 1 ↔
      ∀ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) % 2 = 1 := by
    rw [← Nat.odd_iff]
    constructor
    · intro h p hp
      rw [← Nat.odd_iff]
      exact Odd.of_dvd_nat h (Finset.dvd_prod_of_mem _ hp)
    · intro h
      have : Odd (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) :=
        Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun p hp => Nat.odd_iff.mpr (h p hp))
      exact this
  rw [hprod_odd]
  constructor <;> intro h p hp
  · have := h p hp
    rw [hmod2 p hp] at this
    exact Nat.even_iff.mpr (by omega)
  · rw [hmod2 p hp]
    have := Nat.even_iff.mp (h p hp)
    omega

private lemma isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  constructor
  · rintro ⟨k, rfl⟩ p hp
    have hk0 : k ≠ 0 := by intro h; subst h; simp at hn
    rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
    exact ⟨k.factorization p, rfl⟩
  · intro heven
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    calc n
        = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (prod_factorization_eq hn).symm
      _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2) * p ^ (n.factorization p / 2) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_add]
          congr 1
          obtain ⟨t, ht⟩ := heven p hp
          omega

private lemma fourth_pow_of_four_dvd_factorization {n : ℕ} (hn : n ≠ 0)
    (h4 : ∀ p ∈ n.primeFactors, 4 ∣ n.factorization p) :
    ∃ k : ℕ, k ^ 4 = n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 4), ?_⟩
  rw [← Finset.prod_pow]
  conv_rhs => rw [← prod_factorization_eq hn]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul]
  congr 1
  obtain ⟨t, ht⟩ := h4 p hp
  omega

private lemma sum_succ_mod_two (e : ℕ) :
    (∑ j ∈ range (e + 1), (j + 1)) % 2 = 1 ↔ e % 4 = 0 ∨ e % 4 = 1 := by
  have hmod_val : ∀ k : ℕ, (∑ j ∈ range (k + 1), (j + 1)) % 2 =
      if k % 4 = 0 ∨ k % 4 = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      split_ifs <;> omega
  rw [hmod_val]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro h0; cases h0
    · intro h1; exact (h h1).elim

private lemma dtau_odd_iff {n : ℕ} (ho : Odd n) :
    Odd (∑ d ∈ n.divisors, d * σ 0 d) ↔
      ∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1 := by
  have hn0 : n ≠ 0 := by intro h; subst h; simp at ho
  -- Prove multiplicativity on finite products of pairwise coprime numbers
  have hprod : (∑ d ∈ n.divisors, d * σ 0 d) =
      ∏ p ∈ n.primeFactors, (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d) := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∑ d ∈ (∏ p ∈ s, p ^ n.factorization p).divisors, d * σ 0 d) =
          ∏ p ∈ s, (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp [ArithmeticFunction.sigma_zero_apply]
      | cons a s ha ih =>
        intro hs
        rw [Finset.prod_cons, Finset.prod_cons]
        have ha_prime : a.Prime := hs a (Finset.mem_cons_self a s)
        have hcop : (a ^ n.factorization a).Coprime (∏ p ∈ s, p ^ n.factorization p) := by
          apply Nat.Coprime.prod_right
          intro b hb
          have hb_prime : b.Prime := hs b (Finset.mem_cons_of_mem hb)
          have hne : a ≠ b := fun h => ha (h ▸ hb)
          exact ((Nat.coprime_primes ha_prime hb_prime).mpr hne).pow _ _
        rw [dtau_mul hcop, ih (fun p hp => hs p (Finset.mem_cons_of_mem hp))]
    conv_lhs => rw [← prod_factorization_eq hn0]
    exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hprod]
  have hprod_odd : Odd (∏ p ∈ n.primeFactors, (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d)) ↔
      ∀ p ∈ n.primeFactors, Odd (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d) := by
    constructor
    · intro h p hp
      exact Odd.of_dvd_nat h (Finset.dvd_prod_of_mem _ hp)
    · intro h
      exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one h
  rw [hprod_odd]
  apply forall₂_congr
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := by
    have h2 := hpp.odd_of_ne_two (by
      intro h2; subst h2
      exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    exact Nat.odd_iff.mp h2
  rw [dtau_prime_pow p hpp, Nat.odd_iff]
  have hmod2 : (∑ j ∈ range (n.factorization p + 1), p ^ j * (j + 1)) % 2 =
      (∑ j ∈ range (n.factorization p + 1), (j + 1)) % 2 := by
    rw [Finset.sum_nat_mod]
    symm
    rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h12 : 1 % 2 = 1 := rfl
    rw [Nat.mul_mod, Nat.pow_mod, hp_odd, one_pow, h12, one_mul, Nat.mod_mod]
  rw [hmod2, sum_succ_mod_two]

private lemma mod_p_obstruction {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (heq : 2 * (n * σ 0 n) = (∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n) :
    let m' := n / p ^ n.factorization p
    p ∣ (∑ d ∈ m'.divisors, d * σ 0 d) + σ 1 m' := by
  intro m'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpe_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hn_split : n = p ^ n.factorization p * m' := (Nat.mul_div_cancel' hpe_dvd).symm
  have hcop : (p ^ n.factorization p).Coprime m' := by
    have hnd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hpp hn.ne'
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd).pow_left _
  have hF_mul : (∑ d ∈ n.divisors, d * σ 0 d) =
      (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d) * (∑ d ∈ m'.divisors, d * σ 0 d) := by
    conv_lhs => rw [hn_split]
    exact dtau_mul hcop
  have hS_mul : σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 m' := by
    conv_lhs => rw [hn_split]
    exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have hF_mod : (∑ d ∈ (p ^ n.factorization p).divisors, d * σ 0 d) ≡ 1 [MOD p] := by
    rw [dtau_prime_pow p hpp, Nat.ModEq]
    rw [Finset.sum_nat_mod]
    have hsum : ∑ j ∈ range (n.factorization p + 1), p ^ j * (j + 1) % p =
        1 % p + ∑ j ∈ range (n.factorization p), (p ^ (j + 1) * (j + 2)) % p := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hsum]
    have hzero : ∑ j ∈ range (n.factorization p), (p ^ (j + 1) * (j + 2)) % p = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
    rw [hzero, add_zero, Nat.mod_mod]
  have hS_mod : σ 1 (p ^ n.factorization p) ≡ 1 [MOD p] := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hpp, Nat.ModEq]
    rw [Finset.sum_nat_mod]
    have hsum : ∑ j ∈ range (n.factorization p + 1), p ^ j % p =
        1 % p + ∑ j ∈ range (n.factorization p), (p ^ (j + 1)) % p := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hzero : ∑ j ∈ range (n.factorization p), (p ^ (j + 1)) % p = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
    simp_rw [mul_one]
    rw [hsum, hzero, add_zero, Nat.mod_mod]
  have hp_dvd_lhs : p ∣ 2 * (n * σ 0 n) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _) _
  have hmod_rhs : ((∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n) ≡
      ((∑ d ∈ m'.divisors, d * σ 0 d) + σ 1 m') [MOD p] := by
    rw [hF_mul, hS_mul]
    have h1 := hF_mod.mul_right (∑ d ∈ m'.divisors, d * σ 0 d)
    have h2 := hS_mod.mul_right (σ 1 m')
    simpa only [one_mul] using h1.add h2
  rw [← heq] at hmod_rhs
  exact (Nat.modEq_zero_iff_dvd.mp (hmod_rhs.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd_lhs)))

private lemma sigma_one_mul_totient_le_sq (n : ℕ) (hn : 0 < n) :
    σ 1 n * n.totient ≤ n ^ 2 := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      σ 1 (∏ p ∈ s, p ^ n.factorization p) * (∏ p ∈ s, p ^ n.factorization p).totient ≤
        (∏ p ∈ s, p ^ n.factorization p) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s ha ih =>
      intro hs
      simp only [Finset.prod_cons]
      have ha_prime : a.Prime := hs a (Finset.mem_cons_self a s)
      have hcop : (a ^ n.factorization a).Coprime (∏ p ∈ s, p ^ n.factorization p) := by
        apply Nat.Coprime.prod_right
        intro b hb
        have hb_prime : b.Prime := hs b (Finset.mem_cons_of_mem hb)
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact ((Nat.coprime_primes ha_prime hb_prime).mpr hne).pow _ _
      rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
        Nat.totient_mul hcop, mul_pow]
      have hbase : σ 1 (a ^ n.factorization a) * (a ^ n.factorization a).totient ≤
          (a ^ n.factorization a) ^ 2 := by
        set e := n.factorization a
        by_cases he : e = 0
        · simp [he]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he
          rw [hk, ArithmeticFunction.sigma_apply_prime_pow ha_prime,
            Nat.totient_prime_pow_succ ha_prime]
          have hgeom : (∑ j ∈ range (k + 2), a ^ j) * (a - 1) = a ^ (k + 2) - 1 := by
            have h1 : ∀ m : ℕ, (∑ j ∈ range m, a ^ j) * (a - 1) = a ^ m - 1 := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [Finset.sum_range_succ, add_mul, ihm]
                have ha1 : 1 ≤ a := ha_prime.pos
                have hp1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha1
                zify [ha1, hp1, Nat.one_le_pow (m + 1) a ha1]
                ring
            exact h1 (k + 2)
          simp_rw [mul_one]
          calc (∑ j ∈ range (k + 2), a ^ j) * (a ^ k * (a - 1))
              = ((∑ j ∈ range (k + 2), a ^ j) * (a - 1)) * a ^ k := by ring
            _ = (a ^ (k + 2) - 1) * a ^ k := by rw [hgeom]
            _ ≤ a ^ (k + 2) * a ^ k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ = (a ^ (k + 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
      have hrest := ih (fun p hp => hs p (Finset.mem_cons_of_mem hp))
      calc (σ 1 (a ^ n.factorization a) * σ 1 (∏ p ∈ s, p ^ n.factorization p)) *
              ((a ^ n.factorization a).totient * (∏ p ∈ s, p ^ n.factorization p).totient)
          = (σ 1 (a ^ n.factorization a) * (a ^ n.factorization a).totient) *
              (σ 1 (∏ p ∈ s, p ^ n.factorization p) * (∏ p ∈ s, p ^ n.factorization p).totient) := by ring
        _ ≤ (a ^ n.factorization a) ^ 2 * (∏ p ∈ s, p ^ n.factorization p) ^ 2 :=
            Nat.mul_le_mul hbase hrest
  conv_lhs => rw [← prod_factorization_eq hn.ne']
  conv_rhs => rw [← prod_factorization_eq hn.ne']
  exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma stronger_totient_bound {n : ℕ} (hn : 1 < n)
    (heq : 2 * (n * σ 0 n) = (∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n) :
    2 * σ 0 n * n.totient < (σ 0 n + 1) * n := by
  have hF_lt : (∑ d ∈ n.divisors, d * σ 0 d) < σ 0 n * σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro d hd
      have hsub : d.divisors ⊆ n.divisors :=
        Nat.divisors_subset_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
      have hle : σ 0 d ≤ σ 0 n := by
        simp only [ArithmeticFunction.sigma_zero_apply]
        exact Finset.card_le_card hsub
      nlinarith
    · refine ⟨1, Nat.one_mem_divisors.mpr (by omega), ?_⟩
      have hσ1 : σ 0 1 = 1 := by simp
      have hσn : 2 ≤ σ 0 n := by
        simp only [ArithmeticFunction.sigma_zero_apply]
        have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Nat.one_mem_divisors.mpr (by omega)
          · rw [hx]; exact Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
        calc 2 = ({1, n} : Finset ℕ).card := by rw [Finset.card_pair (by omega)]
          _ ≤ n.divisors.card := Finset.card_le_card hsub
      rw [hσ1]
      omega
  have h2T_lt : 2 * n * σ 0 n < (σ 0 n + 1) * σ 1 n := by
    have hmul : 2 * n * σ 0 n = 2 * (n * σ 0 n) := by ring
    have hdist : (σ 0 n + 1) * σ 1 n = σ 0 n * σ 1 n + σ 1 n := by ring
    omega
  have hφ_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hprod_lt : (2 * n * σ 0 n) * n.totient < ((σ 0 n + 1) * σ 1 n) * n.totient :=
    Nat.mul_lt_mul_of_pos_right h2T_lt hφ_pos
  have hle_sq : σ 1 n * n.totient ≤ n ^ 2 := sigma_one_mul_totient_le_sq n (by omega)
  have hfinal : n * (2 * σ 0 n * n.totient) < n * ((σ 0 n + 1) * n) := calc
    n * (2 * σ 0 n * n.totient) = (2 * n * σ 0 n) * n.totient := by ring
    _ < ((σ 0 n + 1) * σ 1 n) * n.totient := hprod_lt
    _ = (σ 0 n + 1) * (σ 1 n * n.totient) := by ring
    _ ≤ (σ 0 n + 1) * n ^ 2 := Nat.mul_le_mul_left _ hle_sq
    _ = n * ((σ 0 n + 1) * n) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

/-- Odd 4th-power multiples of 3 with at least 5 distinct prime factors, satisfying
the mod-`p` congruence and stronger totient-divisor bound. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ∣ n → 5 ≤ n.primeFactors.card → 2 * n.totient < n →
  2 * σ 0 n * n.totient < (σ 0 n + 1) * n →
  (∃ k : ℕ, k ^ 4 = n) →
  (∀ p ∈ n.primeFactors,
    p ∣ (∑ d ∈ (n / p ^ n.factorization p).divisors, d * σ 0 d) +
      σ 1 (n / p ^ n.factorization p)) →
  OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- Odd non-square multiples of 3 with at least 5 distinct prime factors, having some prime
exponent `≡ 2` or `3 (mod 4)`, satisfying the mod-`p` congruence and stronger totient-divisor bound. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ∣ n → 5 ≤ n.primeFactors.card → 2 * n.totient < n →
  2 * σ 0 n * n.totient < (σ 0 n + 1) * n →
  ¬ IsSquare n →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2 ∨ n.factorization p % 4 = 3) →
  (∀ p ∈ n.primeFactors,
    p ∣ (∑ d ∈ (n / p ^ n.factorization p).divisors, d * σ 0 d) +
      σ 1 (n / p ^ n.factorization p)) →
  OeisA245212.a n ≠ (σ 1 n : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 n ho h3 hcard hφ ha
  have hn1 : 1 < n := by
    by_contra! hle
    interval_cases n
    · simp at hcard
    · simp at hcard
  have hn0 : 0 < n := by omega
  have heq : 2 * (n * σ 0 n) = (∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n :=
    (a_eq_sigma_iff n hn0).mp ha
  have hstrong : 2 * σ 0 n * n.totient < (σ 0 n + 1) * n := stronger_totient_bound hn1 heq
  have hmodp : ∀ p ∈ n.primeFactors,
      p ∣ (∑ d ∈ (n / p ^ n.factorization p).divisors, d * σ 0 d) +
        σ 1 (n / p ^ n.factorization p) :=
    fun p hp => mod_p_obstruction hn0 hp heq
  have hparity : Odd (∑ d ∈ n.divisors, d * σ 0 d) ↔ Odd (σ 1 n) := by
    have hsum_even : Even ((∑ d ∈ n.divisors, d * σ 0 d) + σ 1 n) := ⟨n * σ 0 n, by omega⟩
    rw [Nat.even_add] at hsum_even
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
    exact not_congr hsum_even
  by_cases hsq : IsSquare n
  · have hS_odd : Odd (σ 1 n) :=
      (sigma_one_odd_iff_even_exp ho).mpr ((isSquare_iff_even_factorization hn0.ne').mp hsq)
    have hF_odd := hparity.mpr hS_odd
    have h4 : ∀ p ∈ n.primeFactors, 4 ∣ n.factorization p := by
      intro p hp
      have he := Nat.even_iff.mp ((isSquare_iff_even_factorization hn0.ne').mp hsq p hp)
      have hf := (dtau_odd_iff ho).mp hF_odd p hp
      omega
    exact h1 n ho h3 hcard hφ hstrong (fourth_pow_of_four_dvd_factorization hn0.ne' h4) hmodp ha
  · have hS_not_odd : ¬ Odd (σ 1 n) := by
      intro hS_odd
      exact hsq ((isSquare_iff_even_factorization hn0.ne').mpr ((sigma_one_odd_iff_even_exp ho).mp hS_odd))
    have hF_not_odd : ¬ Odd (∑ d ∈ n.divisors, d * σ 0 d) := fun hF => hS_not_odd (hparity.mp hF)
    have hex : ∃ p ∈ n.primeFactors, n.factorization p % 4 = 2 ∨ n.factorization p % 4 = 3 := by
      by_contra! hall
      apply hF_not_odd
      rw [dtau_odd_iff ho]
      intro p hp
      have ⟨h2', h3'⟩ := hall p hp
      omega
    exact h2 n ho h3 hcard hφ hstrong hsq hex hmodp ha

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1
