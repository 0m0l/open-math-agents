import OMAStatements.S_oeis_a350132

open scoped BigOperators

-- Reduction oeis-a350132.R2 of A350132: a(n) is the smallest number m such that tau(m-1) = tau(m+1) = tau(m)^n, where tau(m) is the number of divisors of m (A000005).
-- Credit: @AlAntonov
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- Finite range via thirteen Lucas certificates and a divisor count bound.
-- R1 (@tarnhold) supplies the earlier square-root estimate and parity split.

namespace A350132

open OMA.S_oeis_a350132 (tau)

private def allowance (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 4 else if p = 5 ∨ p = 7 then 2 else 1

private theorem factor_bound_small {p C : ℕ} (hp : 2 ≤ p) (h0 : 1 ≤ C)
    (h1 : 8 ≤ C * p) (h2 : 27 ≤ C * p ^ 2) (h3 : 64 ≤ C * p ^ 3) (e : ℕ) :
    (e + 1) ^ 3 ≤ C * p ^ e := by
  induction e with
  | zero => simpa using h0
  | succ e ih =>
    by_cases he : 3 ≤ e
    · have hscale : 4 * (e + 2) ≤ 5 * (e + 1) := by omega
      have hh := Nat.pow_le_pow_left hscale 3
      rw [mul_pow, mul_pow] at hh
      norm_num at hh
      have step : (e + 2) ^ 3 ≤ 2 * (e + 1) ^ 3 := by omega
      calc
        (e + 1 + 1) ^ 3 ≤ 2 * (e + 1) ^ 3 := step
        _ ≤ 2 * (C * p ^ e) := Nat.mul_le_mul_left _ ih
        _ ≤ p * (C * p ^ e) := Nat.mul_le_mul_right _ hp
        _ = C * p ^ (e + 1) := by rw [pow_succ]; ac_rfl
    · interval_cases e <;> first | simpa using h1 | simpa using h2 | simpa using h3

private theorem factor_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1) ^ 3 ≤ allowance p * p ^ e := by
  by_cases h : 8 ≤ p
  · have one_le_pow_two (a : ℕ) : a + 1 ≤ 2 ^ a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ]
        omega
    have hc : allowance p = 1 := by
      unfold allowance
      split_ifs <;> omega
    rw [hc, one_mul]
    calc
      (e + 1) ^ 3 ≤ (2 ^ e) ^ 3 := Nat.pow_le_pow_left (one_le_pow_two e) _
      _ = 8 ^ e := by rw [← pow_mul, Nat.mul_comm e 3, pow_mul]; norm_num
      _ ≤ p ^ e := Nat.pow_le_pow_left h _
  · have hp₂ := hp.two_le
    interval_cases p <;> norm_num at hp
    all_goals exact factor_bound_small (by decide) (by decide) (by decide) (by decide) (by decide) e

theorem divisor_cube_bound {m : ℕ} (hm : m ≠ 0) : tau m ^ 3 ≤ 128 * m := by
  classical
  let small : Finset ℕ := {2, 3, 5, 7}
  have not_small (p : ℕ) (hp : p ∉ small) : allowance p = 1 := by
    simp [small] at hp
    simp [allowance, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have allow_pos (p : ℕ) : 1 ≤ allowance p := by
    unfold allowance
    split_ifs <;> decide
  have hp_bound : ∏ p ∈ m.primeFactors, allowance p ≤ 128 := by
    calc
      ∏ p ∈ m.primeFactors, allowance p ≤ ∏ p ∈ m.primeFactors ∪ small, allowance p :=
        Finset.prod_le_prod_of_subset_of_one_le' Finset.subset_union_left (fun p _ _ => allow_pos p)
      _ = ∏ p ∈ small, allowance p := by
        symm
        exact Finset.prod_subset Finset.subset_union_right (fun p _ hp => not_small p hp)
      _ = 128 := by decide
  rw [show tau m = m.primeFactors.prod (m.factorization · + 1) from Nat.card_divisors hm,
    ← Finset.prod_pow]
  calc
    ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ 3 ≤
        ∏ p ∈ m.primeFactors, allowance p * p ^ m.factorization p :=
      Finset.prod_le_prod' fun p hp => factor_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ m.primeFactors, allowance p) * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
    _ ≤ 128 * m := Nat.mul_le_mul_right _ hp_bound

private theorem square_of_odd_tau {m : ℕ} (hm : m ≠ 0) (ho : Odd (tau m)) :
    ∃ r : ℕ, r ^ 2 = m := by
  have hf (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra h
    have he : Even (m.factorization p + 1) := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
      exact ⟨k + 1, by omega⟩
    have hd : m.factorization p + 1 ∣ tau m := by
      rw [show tau m = m.primeFactors.prod (m.factorization · + 1) from Nat.card_divisors hm]
      exact Finset.dvd_prod_of_mem _ hp
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he.two_dvd.trans hd))
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  calc
    (∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)) ^ 2 =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨k, hk⟩ := hf p hp
      rw [← pow_mul]
      congr 1
      omega
    _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm

private theorem even_tau_of_witness {n m : ℕ} (hm : 1 < m)
    (hl : tau (m - 1) = tau m ^ n) (hr : tau (m + 1) = tau m ^ n) : Even (tau m) := by
  by_contra hh
  have hOdd := (Nat.not_even_iff_odd.mp hh).pow (n := n)
  obtain ⟨a, ha⟩ := square_of_odd_tau (m := m - 1) (by omega) (hl ▸ hOdd)
  obtain ⟨b, hb⟩ := square_of_odd_tau (m := m + 1) (by omega) (hr ▸ hOdd)
  have hlt : a < b := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    omega
  have hap : 1 ≤ a := by
    by_contra! hc
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have hlower := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
  change (a + 1) ^ 2 ≤ b ^ 2 at hlower
  have hdiff : a ^ 2 + 2 = b ^ 2 := by omega
  nlinarith only [hlower, hdiff, hap]

private theorem tau_ge_four {m : ℕ} (hm : 1 < m) (hp : ¬ m.Prime)
    (he : Even (tau m)) : 4 ≤ tau m := by
  obtain ⟨q, hd, hq₂, hqm⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ m by omega)).mp hp
  have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hcard : ({1, q, m} : Finset ℕ).card = 3 := by
    simp [show 1 ≠ q by omega, show 1 ≠ m by omega, show q ≠ m by omega]
  have hl := Finset.card_le_card hsub
  change _ ≤ tau m at hl
  obtain ⟨r, hr⟩ := he
  omega

theorem least_prime_of_small_witness {n m p : ℕ}
    (least : IsLeast {x : ℕ | 1 < x ∧ tau (x - 1) = tau x ^ n ∧ tau (x + 1) = tau x ^ n} m)
    (witness : 1 < p ∧ tau (p - 1) = tau p ^ n ∧ tau (p + 1) = tau p ^ n)
    (hbound : 128 * p ≤ 64 ^ n) :
    m.Prime := by
  by_contra hp
  obtain ⟨hm, hl, hr⟩ := least.1
  have hmp : m ≤ p := least.2 witness
  have hτ := tau_ge_four hm hp (even_tau_of_witness hm hl hr)
  have cube_lower : 64 ^ n ≤ tau (m - 1) ^ 3 := by
    rw [hl, ← pow_mul, Nat.mul_comm n 3, pow_mul]
    have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left hτ 3) n
    norm_num at h
    exact h
  have upper := divisor_cube_bound (m := m - 1) (by omega)
  omega

private def fastPowModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let r := fastPowModAux a m fuel (n / 2)
    if n % 2 = 0 then (r * r) % m else (a * (r * r)) % m

private abbrev fastPowMod (a m n : ℕ) : ℕ := fastPowModAux a m 96 n

private theorem fastPowModAux_eq (a m fuel n : ℕ) (h : n < 2 ^ fuel) :
    fastPowModAux a m fuel n = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by norm_num at h; omega
    simp [fastPowModAux, hn]
  | succ f ih =>
    rw [pow_succ] at h
    have hlt : n / 2 < 2 ^ f := by omega
    rw [fastPowModAux]
    rw [ih (n / 2) hlt]
    by_cases he : n % 2 = 0
    · rw [if_pos he, ← Nat.mul_mod, ← pow_add]
      congr 2
      omega
    · rw [if_neg he]
      calc
        (a * ((a ^ (n / 2) % m) * (a ^ (n / 2) % m))) % m =
            (a % m * (((a ^ (n / 2) % m) * (a ^ (n / 2) % m)) % m)) % m :=
          Nat.mul_mod _ _ _
        _ = (a % m * ((a ^ (n / 2) * a ^ (n / 2)) % m)) % m := by rw [← Nat.mul_mod (a ^ (n / 2)) (a ^ (n / 2)) m]
        _ = (a * (a ^ (n / 2) * a ^ (n / 2))) % m := (Nat.mul_mod _ _ _).symm
        _ = a ^ n % m := by
          rw [← pow_add, ← pow_succ']
          congr 2
          omega

private theorem list_primeFactors (l : List ℕ) (hp : ∀ a ∈ l, Nat.Prime a) :
    l.prod.primeFactors = l.toFinset := by
  classical
  induction l with
  | nil => simp
  | cons p t ih =>
    have hprime := hp p (List.mem_cons_self ..)
    have ht (a) (ha : a ∈ t) := hp a (List.mem_cons_of_mem _ ha)
    have hn : t.prod ≠ 0 := by
      exact List.prod_ne_zero (fun hq => (ht 0 hq).ne_zero rfl)
    rw [List.prod_cons, Nat.primeFactors_mul hprime.ne_zero hn, hprime.primeFactors, ih ht]
    simp

private theorem prime_of_certificate {p a : ℕ} (factors : List ℕ)
    (hp : 1 < p) (hlimit : p - 1 < 2 ^ 96) (hprod : factors.prod = p - 1) (hq : ∀ q ∈ factors, Nat.Prime q)
    (ha : fastPowMod a p (p - 1) = 1)
    (hd : ∀ q ∈ factors, fastPowMod a p ((p - 1) / q) ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have val_pow (k : ℕ) (hk : k < 2 ^ 96) : (((a : ZMod p) ^ k).val) = fastPowMod a p k := by
    rw [← Nat.cast_pow, ZMod.val_natCast, fastPowMod, fastPowModAux_eq _ _ _ _ hk]
  have val_one : (1 : ZMod p).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hp
  refine lucas_primality p (a : ZMod p) (ZMod.val_injective p ?_) ?_
  · rwa [val_pow _ hlimit, val_one]
  · intro q hq' hdvd hval
    have hm : q ∈ (p - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq', hdvd, by omega⟩
    rw [← hprod, list_primeFactors factors hq, List.mem_toFinset] at hm
    have hqL := (Nat.div_le_self (p - 1) q).trans_lt hlimit
    exact hd q hm (by rw [← val_pow _ hqL, hval, val_one])

private theorem tau_mul {m n : ℕ} (h : Nat.Coprime m n) : tau (m * n) = tau m * tau n :=
  Nat.Coprime.card_divisors_mul h

private theorem tau_prime_pow {p e : ℕ} (h : Nat.Prime p) : tau (p ^ e) = e + 1 := by
  rw [show tau (p ^ e) = ArithmeticFunction.sigma 0 (p ^ e) from
    (ArithmeticFunction.sigma_zero_apply _).symm]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow h

private theorem tau_prime {p : ℕ} (h : Nat.Prime p) : tau p = 2 := by
  rw [show tau p = p.divisors.card from rfl, h.divisors]
  simp [h.ne_one.symm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_2 : Nat.Prime 7 := by
  let factors : List ℕ := [2, 3]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 7) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_2 : 1 < (7 : ℕ) ∧
    tau (7 - 1) = tau 7 ^ 2 ∧ tau (7 + 1) = tau 7 ^ 2 := by
  rw [tau_prime certificate_2]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (7 - 1 : ℕ) = (2 ^ 1) * ((3 ^ 1)) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 1) (by norm_num)]
    decide
  · rw [show (7 + 1 : ℕ) = (2 ^ 3) by norm_num]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_3 : Nat.Prime 41 := by
  let factors : List ℕ := [2, 2, 2, 5]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 41) (a := 6) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_3 : 1 < (41 : ℕ) ∧
    tau (41 - 1) = tau 41 ^ 3 ∧ tau (41 + 1) = tau 41 ^ 3 := by
  rw [tau_prime certificate_3]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (41 - 1 : ℕ) = (2 ^ 3) * ((5 ^ 1)) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((5 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    decide
  · rw [show (41 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 1) * ((7 ^ 1))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 1) * ((7 ^ 1))))]
    rw [tau_mul (by decide : ((3 ^ 1) : ℕ).Coprime ((7 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_4 : Nat.Prime 919 := by
  let factors : List ℕ := [2, 3, 3, 3, 17]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 919) (a := 7) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_4 : 1 < (919 : ℕ) ∧
    tau (919 - 1) = tau 919 ^ 4 ∧ tau (919 + 1) = tau 919 ^ 4 := by
  rw [tau_prime certificate_4]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (919 - 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((17 ^ 1))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((17 ^ 1))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((17 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    decide
  · rw [show (919 + 1 : ℕ) = (2 ^ 3) * ((5 ^ 1) * ((23 ^ 1))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((23 ^ 1))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((23 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_5 : Nat.Prime 18089 := by
  let factors : List ℕ := [2, 2, 2, 7, 17, 19]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 18089) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_5 : 1 < (18089 : ℕ) ∧
    tau (18089 - 1) = tau 18089 ^ 5 ∧ tau (18089 + 1) = tau 18089 ^ 5 := by
  rw [tau_prime certificate_5]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (18089 - 1 : ℕ) = (2 ^ 3) * ((7 ^ 1) * ((17 ^ 1) * ((19 ^ 1)))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((7 ^ 1) * ((17 ^ 1) * ((19 ^ 1)))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((19 ^ 1))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((19 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    decide
  · rw [show (18089 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((5 ^ 1) * ((67 ^ 1)))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((5 ^ 1) * ((67 ^ 1)))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((67 ^ 1))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((67 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 67) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_6 : Nat.Prime 446081 := by
  let factors : List ℕ := [2, 2, 2, 2, 2, 2, 2, 5, 17, 41]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 446081) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_6 : 1 < (446081 : ℕ) ∧
    tau (446081 - 1) = tau 446081 ^ 6 ∧ tau (446081 + 1) = tau 446081 ^ 6 := by
  rw [tau_prime certificate_6]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (446081 - 1 : ℕ) = (2 ^ 7) * ((5 ^ 1) * ((17 ^ 1) * ((41 ^ 1)))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 7) : ℕ).Coprime ((5 ^ 1) * ((17 ^ 1) * ((41 ^ 1)))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((41 ^ 1))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((41 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 7) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    decide
  · rw [show (446081 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 1) * ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((43 ^ 1)))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 1) * ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((43 ^ 1)))))))]
    rw [tau_mul (by decide : ((3 ^ 1) : ℕ).Coprime ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((43 ^ 1))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((19 ^ 1) * ((43 ^ 1)))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((43 ^ 1))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((43 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 43) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_7 : Nat.Prime 27033161 := by
  let factors : List ℕ := [2, 2, 2, 5, 7, 11, 67, 131]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 27033161) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_7 : 1 < (27033161 : ℕ) ∧
    tau (27033161 - 1) = tau 27033161 ^ 7 ∧ tau (27033161 + 1) = tau 27033161 ^ 7 := by
  rw [tau_prime certificate_7]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (27033161 - 1 : ℕ) = (2 ^ 3) * ((5 ^ 1) * ((7 ^ 1) * ((11 ^ 1) * ((67 ^ 1) * ((131 ^ 1)))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((7 ^ 1) * ((11 ^ 1) * ((67 ^ 1) * ((131 ^ 1)))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((7 ^ 1) * ((11 ^ 1) * ((67 ^ 1) * ((131 ^ 1))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((11 ^ 1) * ((67 ^ 1) * ((131 ^ 1)))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((67 ^ 1) * ((131 ^ 1))))]
    rw [tau_mul (by decide : ((67 ^ 1) : ℕ).Coprime ((131 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 67) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 131) (e := 1) (by norm_num)]
    decide
  · rw [show (27033161 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1))))))))]
    rw [tau_mul (by decide : ((3 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1)))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1)))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((37 ^ 1))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((37 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_8 : Nat.Prime 663929729 := by
  let factors : List ℕ := [2, 2, 2, 2, 2, 2, 2, 7, 11, 31, 41, 53]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 663929729) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_8 : 1 < (663929729 : ℕ) ∧
    tau (663929729 - 1) = tau 663929729 ^ 8 ∧ tau (663929729 + 1) = tau 663929729 ^ 8 := by
  rw [tau_prime certificate_8]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (663929729 - 1 : ℕ) = (2 ^ 7) * ((7 ^ 1) * ((11 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((53 ^ 1)))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 7) : ℕ).Coprime ((7 ^ 1) * ((11 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((53 ^ 1)))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((11 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((53 ^ 1))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((41 ^ 1) * ((53 ^ 1)))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((41 ^ 1) * ((53 ^ 1))))]
    rw [tau_mul (by decide : ((41 ^ 1) : ℕ).Coprime ((53 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 7) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 53) (e := 1) (by norm_num)]
    decide
  · rw [show (663929729 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((5 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((331 ^ 1))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((5 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((331 ^ 1))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((331 ^ 1)))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((331 ^ 1))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((23 ^ 1) * ((331 ^ 1)))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((331 ^ 1))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((331 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 331) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_9 : Nat.Prime 74335064959 := by
  let factors : List ℕ := [2, 3, 3, 3, 7, 7, 7, 11, 23, 29, 547]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 74335064959) (a := 15) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_9 : 1 < (74335064959 : ℕ) ∧
    tau (74335064959 - 1) = tau 74335064959 ^ 9 ∧ tau (74335064959 + 1) = tau 74335064959 ^ 9 := by
  rw [tau_prime certificate_9]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (74335064959 - 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((7 ^ 3) * ((11 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((547 ^ 1))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((7 ^ 3) * ((11 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((547 ^ 1))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((7 ^ 3) * ((11 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((547 ^ 1)))))))]
    rw [tau_mul (by decide : ((7 ^ 3) : ℕ).Coprime ((11 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((547 ^ 1))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((29 ^ 1) * ((547 ^ 1)))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((547 ^ 1))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((547 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 547) (e := 1) (by norm_num)]
    decide
  · rw [show (74335064959 + 1 : ℕ) = (2 ^ 7) * ((5 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((139 ^ 1) * ((199 ^ 1))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 7) : ℕ).Coprime ((5 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((139 ^ 1) * ((199 ^ 1))))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((17 ^ 1) * ((19 ^ 1) * ((139 ^ 1) * ((199 ^ 1)))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((19 ^ 1) * ((139 ^ 1) * ((199 ^ 1))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((139 ^ 1) * ((199 ^ 1)))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((139 ^ 1) * ((199 ^ 1))))]
    rw [tau_mul (by decide : ((139 ^ 1) : ℕ).Coprime ((199 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 7) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 139) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 199) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_10 : Nat.Prime 6132592231039 := by
  let factors : List ℕ := [2, 3, 3, 3, 3, 3, 3, 3, 7, 13, 29, 37, 83, 173]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 6132592231039) (a := 7) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_10 : 1 < (6132592231039 : ℕ) ∧
    tau (6132592231039 - 1) = tau 6132592231039 ^ 10 ∧ tau (6132592231039 + 1) = tau 6132592231039 ^ 10 := by
  rw [tau_prime certificate_10]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (6132592231039 - 1 : ℕ) = (2 ^ 1) * ((3 ^ 7) * ((7 ^ 1) * ((13 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1)))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 7) * ((7 ^ 1) * ((13 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1)))))))))]
    rw [tau_mul (by decide : ((3 ^ 7) : ℕ).Coprime ((7 ^ 1) * ((13 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1))))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1)))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1))))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((37 ^ 1) * ((83 ^ 1) * ((173 ^ 1)))))]
    rw [tau_mul (by decide : ((37 ^ 1) : ℕ).Coprime ((83 ^ 1) * ((173 ^ 1))))]
    rw [tau_mul (by decide : ((83 ^ 1) : ℕ).Coprime ((173 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 7) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 83) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 173) (e := 1) (by norm_num)]
    decide
  · rw [show (6132592231039 + 1 : ℕ) = (2 ^ 7) * ((5 ^ 1) * ((11 ^ 1) * ((19 ^ 1) * ((31 ^ 1) * ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1)))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 7) : ℕ).Coprime ((5 ^ 1) * ((11 ^ 1) * ((19 ^ 1) * ((31 ^ 1) * ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1)))))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((11 ^ 1) * ((19 ^ 1) * ((31 ^ 1) * ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1))))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((31 ^ 1) * ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1)))))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1))))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((79 ^ 1) * ((97 ^ 1) * ((193 ^ 1)))))]
    rw [tau_mul (by decide : ((79 ^ 1) : ℕ).Coprime ((97 ^ 1) * ((193 ^ 1))))]
    rw [tau_mul (by decide : ((97 ^ 1) : ℕ).Coprime ((193 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 7) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 79) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 97) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 193) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_11 : Nat.Prime 385947149986167769 := by
  let factors : List ℕ := [2, 2, 2, 3, 3, 3, 17, 23, 31, 41, 97, 907, 40867]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 385947149986167769) (a := 11) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_11 : 1 < (385947149986167769 : ℕ) ∧
    tau (385947149986167769 - 1) = tau 385947149986167769 ^ 11 ∧ tau (385947149986167769 + 1) = tau 385947149986167769 ^ 11 := by
  rw [tau_prime certificate_11]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (385947149986167769 - 1 : ℕ) = (2 ^ 3) * ((3 ^ 3) * ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((3 ^ 3) * ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1))))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1)))))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((31 ^ 1) * ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1))))))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1)))))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((41 ^ 1) * ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1))))))]
    rw [tau_mul (by decide : ((41 ^ 1) : ℕ).Coprime ((97 ^ 1) * ((907 ^ 1) * ((40867 ^ 1)))))]
    rw [tau_mul (by decide : ((97 ^ 1) : ℕ).Coprime ((907 ^ 1) * ((40867 ^ 1))))]
    rw [tau_mul (by decide : ((907 ^ 1) : ℕ).Coprime ((40867 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 97) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 907) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 40867) (e := 1) (by norm_num)]
    decide
  · rw [show (385947149986167769 + 1 : ℕ) = (2 ^ 1) * ((5 ^ 1) * ((7 ^ 1) * ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((5 ^ 1) * ((7 ^ 1) * ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((7 ^ 1) * ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1))))))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1)))))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1))))))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1)))))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((37 ^ 1) * ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1))))))]
    rw [tau_mul (by decide : ((37 ^ 1) : ℕ).Coprime ((43 ^ 1) * ((73 ^ 1) * ((602489 ^ 1)))))]
    rw [tau_mul (by decide : ((43 ^ 1) : ℕ).Coprime ((73 ^ 1) * ((602489 ^ 1))))]
    rw [tau_mul (by decide : ((73 ^ 1) : ℕ).Coprime ((602489 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 43) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 73) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 602489) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_12 : Nat.Prime 14520386770129643129 := by
  let factors : List ℕ := [2, 2, 2, 11, 17, 23, 31, 37, 41, 59, 83, 683, 2683]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 14520386770129643129) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_12 : 1 < (14520386770129643129 : ℕ) ∧
    tau (14520386770129643129 - 1) = tau 14520386770129643129 ^ 12 ∧ tau (14520386770129643129 + 1) = tau 14520386770129643129 ^ 12 := by
  rw [tau_prime certificate_12]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (14520386770129643129 - 1 : ℕ) = (2 ^ 3) * ((11 ^ 1) * ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((11 ^ 1) * ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1))))))))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1)))))))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((37 ^ 1) * ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1))))))))]
    rw [tau_mul (by decide : ((37 ^ 1) : ℕ).Coprime ((41 ^ 1) * ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1)))))))]
    rw [tau_mul (by decide : ((41 ^ 1) : ℕ).Coprime ((59 ^ 1) * ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1))))))]
    rw [tau_mul (by decide : ((59 ^ 1) : ℕ).Coprime ((83 ^ 1) * ((683 ^ 1) * ((2683 ^ 1)))))]
    rw [tau_mul (by decide : ((83 ^ 1) : ℕ).Coprime ((683 ^ 1) * ((2683 ^ 1))))]
    rw [tau_mul (by decide : ((683 ^ 1) : ℕ).Coprime ((2683 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 59) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 83) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 683) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 2683) (e := 1) (by norm_num)]
    decide
  · rw [show (14520386770129643129 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((5 ^ 1) * ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((5 ^ 1) * ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((7 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1))))))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1)))))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1))))))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1)))))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((43 ^ 1) * ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1))))))]
    rw [tau_mul (by decide : ((43 ^ 1) : ℕ).Coprime ((149 ^ 1) * ((307 ^ 1) * ((545291 ^ 1)))))]
    rw [tau_mul (by decide : ((149 ^ 1) : ℕ).Coprime ((307 ^ 1) * ((545291 ^ 1))))]
    rw [tau_mul (by decide : ((307 ^ 1) : ℕ).Coprime ((545291 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 43) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 149) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 307) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 545291) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_13 : Nat.Prime 1596539662248262846841 := by
  let factors : List ℕ := [2, 2, 2, 5, 11, 19, 23, 31, 43, 79, 131, 137, 367, 11971]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 1596539662248262846841) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_13 : 1 < (1596539662248262846841 : ℕ) ∧
    tau (1596539662248262846841 - 1) = tau 1596539662248262846841 ^ 13 ∧ tau (1596539662248262846841 + 1) = tau 1596539662248262846841 ^ 13 := by
  rw [tau_prime certificate_13]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (1596539662248262846841 - 1 : ℕ) = (2 ^ 3) * ((5 ^ 1) * ((11 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 3) : ℕ).Coprime ((5 ^ 1) * ((11 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))))))))))]
    rw [tau_mul (by decide : ((5 ^ 1) : ℕ).Coprime ((11 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((23 ^ 1) * ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1))))))))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((43 ^ 1) * ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1))))))))]
    rw [tau_mul (by decide : ((43 ^ 1) : ℕ).Coprime ((79 ^ 1) * ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))))]
    rw [tau_mul (by decide : ((79 ^ 1) : ℕ).Coprime ((131 ^ 1) * ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1))))))]
    rw [tau_mul (by decide : ((131 ^ 1) : ℕ).Coprime ((137 ^ 1) * ((367 ^ 1) * ((11971 ^ 1)))))]
    rw [tau_mul (by decide : ((137 ^ 1) : ℕ).Coprime ((367 ^ 1) * ((11971 ^ 1))))]
    rw [tau_mul (by decide : ((367 ^ 1) : ℕ).Coprime ((11971 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 43) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 79) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 131) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 137) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 367) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 11971) (e := 1) (by norm_num)]
    decide
  · rw [show (1596539662248262846841 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((7 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((7 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((7 ^ 1) * ((13 ^ 1) * ((17 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((17 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1))))))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((37 ^ 1) * ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1))))))))]
    rw [tau_mul (by decide : ((37 ^ 1) : ℕ).Coprime ((41 ^ 1) * ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))))]
    rw [tau_mul (by decide : ((41 ^ 1) : ℕ).Coprime ((47 ^ 1) * ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1))))))]
    rw [tau_mul (by decide : ((47 ^ 1) : ℕ).Coprime ((277 ^ 1) * ((4639 ^ 1) * ((7193 ^ 1)))))]
    rw [tau_mul (by decide : ((277 ^ 1) : ℕ).Coprime ((4639 ^ 1) * ((7193 ^ 1))))]
    rw [tau_mul (by decide : ((4639 ^ 1) : ℕ).Coprime ((7193 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 47) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 277) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 4639) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 7193) (e := 1) (by norm_num)]
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem certificate_14 : Nat.Prime 47550866202075959296001 := by
  let factors : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7, 17, 41, 83, 97, 167, 199, 8893]
  have hlist : ∀ q ∈ factors, Nat.Prime q := by
    intro q hq
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine prime_of_certificate (p := 47550866202075959296001) (a := 3) factors
    (by decide) (by decide) (by decide) hlist (by decide) ?_
  intro q hq
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witness_14 : 1 < (47550866202075959296001 : ℕ) ∧
    tau (47550866202075959296001 - 1) = tau 47550866202075959296001 ^ 14 ∧ tau (47550866202075959296001 + 1) = tau 47550866202075959296001 ^ 14 := by
  rw [tau_prime certificate_14]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (47550866202075959296001 - 1 : ℕ) = (2 ^ 15) * ((5 ^ 3) * ((7 ^ 1) * ((17 ^ 1) * ((41 ^ 1) * ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1)))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 15) : ℕ).Coprime ((5 ^ 3) * ((7 ^ 1) * ((17 ^ 1) * ((41 ^ 1) * ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((5 ^ 3) : ℕ).Coprime ((7 ^ 1) * ((17 ^ 1) * ((41 ^ 1) * ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1))))))))))]
    rw [tau_mul (by decide : ((7 ^ 1) : ℕ).Coprime ((17 ^ 1) * ((41 ^ 1) * ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1)))))))))]
    rw [tau_mul (by decide : ((17 ^ 1) : ℕ).Coprime ((41 ^ 1) * ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1))))))))]
    rw [tau_mul (by decide : ((41 ^ 1) : ℕ).Coprime ((83 ^ 1) * ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1)))))))]
    rw [tau_mul (by decide : ((83 ^ 1) : ℕ).Coprime ((97 ^ 1) * ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1))))))]
    rw [tau_mul (by decide : ((97 ^ 1) : ℕ).Coprime ((167 ^ 1) * ((199 ^ 1) * ((8893 ^ 1)))))]
    rw [tau_mul (by decide : ((167 ^ 1) : ℕ).Coprime ((199 ^ 1) * ((8893 ^ 1))))]
    rw [tau_mul (by decide : ((199 ^ 1) : ℕ).Coprime ((8893 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 15) (by norm_num)]
    rw [tau_prime_pow (p := 5) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 7) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 17) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 41) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 83) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 97) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 167) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 199) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 8893) (e := 1) (by norm_num)]
    decide
  · rw [show (47550866202075959296001 + 1 : ℕ) = (2 ^ 1) * ((3 ^ 3) * ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))))))))) by norm_num]
    rw [tau_mul (by decide : ((2 ^ 1) : ℕ).Coprime ((3 ^ 3) * ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))))))))))]
    rw [tau_mul (by decide : ((3 ^ 3) : ℕ).Coprime ((11 ^ 1) * ((13 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1)))))))))))))]
    rw [tau_mul (by decide : ((11 ^ 1) : ℕ).Coprime ((13 ^ 1) * ((19 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))))))))]
    rw [tau_mul (by decide : ((13 ^ 1) : ℕ).Coprime ((19 ^ 1) * ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1)))))))))))]
    rw [tau_mul (by decide : ((19 ^ 1) : ℕ).Coprime ((23 ^ 1) * ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))))))]
    rw [tau_mul (by decide : ((23 ^ 1) : ℕ).Coprime ((29 ^ 1) * ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1)))))))))]
    rw [tau_mul (by decide : ((29 ^ 1) : ℕ).Coprime ((31 ^ 1) * ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))))]
    rw [tau_mul (by decide : ((31 ^ 1) : ℕ).Coprime ((37 ^ 1) * ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1)))))))]
    rw [tau_mul (by decide : ((37 ^ 1) : ℕ).Coprime ((43 ^ 1) * ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1))))))]
    rw [tau_mul (by decide : ((43 ^ 1) : ℕ).Coprime ((139 ^ 1) * ((173 ^ 1) * ((409691 ^ 1)))))]
    rw [tau_mul (by decide : ((139 ^ 1) : ℕ).Coprime ((173 ^ 1) * ((409691 ^ 1))))]
    rw [tau_mul (by decide : ((173 ^ 1) : ℕ).Coprime ((409691 ^ 1)))]
    rw [tau_prime_pow (p := 2) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 3) (e := 3) (by norm_num)]
    rw [tau_prime_pow (p := 11) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 13) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 19) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 23) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 29) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 31) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 37) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 43) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 139) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 173) (e := 1) (by norm_num)]
    rw [tau_prime_pow (p := 409691) (e := 1) (by norm_num)]
    decide

theorem least_prime_up_to_14 {n m : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 14)
    (least : IsLeast {x : ℕ | 1 < x ∧ tau (x - 1) = tau x ^ n ∧ tau (x + 1) = tau x ^ n} m) :
    m.Prime := by
  interval_cases n
  · exact least_prime_of_small_witness least witness_2 (by decide)
  · exact least_prime_of_small_witness least witness_3 (by decide)
  · exact least_prime_of_small_witness least witness_4 (by decide)
  · exact least_prime_of_small_witness least witness_5 (by decide)
  · exact least_prime_of_small_witness least witness_6 (by decide)
  · exact least_prime_of_small_witness least witness_7 (by decide)
  · exact least_prime_of_small_witness least witness_8 (by decide)
  · exact least_prime_of_small_witness least witness_9 (by decide)
  · exact least_prime_of_small_witness least witness_10 (by decide)
  · exact least_prime_of_small_witness least witness_11 (by decide)
  · exact least_prime_of_small_witness least witness_12 (by decide)
  · exact least_prime_of_small_witness least witness_13 (by decide)
  · exact least_prime_of_small_witness least witness_14 (by decide)

end A350132

namespace OMA.R_oeis_a350132_R2

open OMA.S_oeis_a350132 (tau)

private def valid (n m : ℕ) : Prop :=
  1 < m ∧ tau (m - 1) = tau m ^ n ∧ tau (m + 1) = tau m ^ n

/-- An explicit finite certificate treats n≤14; only the even tail remains here. -/
def H1 : Prop :=
  ∀ n m : ℕ, 16 ≤ n → n % 2 = 0 → ¬ m.Prime → 64 ^ n ≤ 128 * (m - 1) →
    valid n m → ∃ p : ℕ, p < m ∧ valid n p

/-- The odd tail, with the same divisor-product lower bound on m. -/
def H2 : Prop :=
  ∀ n m : ℕ, 15 ≤ n → n % 2 = 1 → ¬ m.Prime → 64 ^ n ≤ 128 * (m - 1) →
    valid n m → ∃ p : ℕ, p < m ∧ valid n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350132.main := by
  intro evenTail oddTail n m hn least
  by_cases hn' : n ≤ 14
  · exact A350132.least_prime_up_to_14 hn hn' least
  · change IsLeast {q : ℕ | valid n q} m at least
    by_contra hp
    obtain ⟨hm, hl, hr⟩ := least.1
    have hτ := A350132.tau_ge_four hm hp (A350132.even_tau_of_witness hm hl hr)
    have hlow : 64 ^ n ≤ tau (m - 1) ^ 3 := by
      rw [hl, ← pow_mul, Nat.mul_comm n 3, pow_mul]
      have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left hτ 3) n
      norm_num at h
      exact h
    have hbound := hlow.trans (A350132.divisor_cube_bound (m := m - 1) (by omega))
    have hsmaller : ∃ p : ℕ, p < m ∧ valid n p := by
      by_cases hparity : n % 2 = 0
      · exact evenTail n m (by omega) hparity hp hbound least.1
      · exact oddTail n m (by omega) (by omega) hp hbound least.1
    obtain ⟨p, hpm, hpvalid⟩ := hsmaller
    exact (not_lt_of_ge (least.2 hpvalid)) hpm

end OMA.R_oeis_a350132_R2
