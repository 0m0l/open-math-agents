import OMAReductions.R_oeis_a350132_R1

-- Reduction oeis-a350132.R1.H2.R1
-- Credit: @kimihiro64
-- The cubic bound is replayed from the companion proof in PR #329815.
-- Fixed Lucas certificate helper adapted from @i-kacba (A253176.R1).

namespace OMA.R_oeis_a350132_R1_H2_R1

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)





private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)


open OMA.S_oeis_a350132 (tau)

private def C (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 3 else if p = 5 ∨ p = 7 then 2 else 1

private theorem C_pos (p : ℕ) : 1 ≤ C p := by
  by_cases h2 : p = 2 <;> by_cases h3 : p = 3 <;> by_cases h57 : p = 5 ∨ p = 7 <;> simp [C, h2, h3, h57]

private theorem localSmall {p k : ℕ} (hp : p.Prime) (hk : k ≤ 3) :
    (k+1)^3 ≤ C p * p^k := by
  rcases le_or_gt 8 p with hp8 | hp8
  · have hC : C p = 1 := by
      simp [C, show p ≠ 2 by omega, show p ≠ 3 by omega, show ¬ (p = 5 ∨ p = 7) by omega]
    rw [hC, one_mul]
    exact (show (k+1)^3 ≤ 8^k by interval_cases k <;> decide).trans
      (Nat.pow_le_pow_left hp8 k)
  · interval_cases p <;> try norm_num at hp <;> interval_cases k <;> decide

private theorem localBound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k+1)^3 ≤ C p * p^k := by
  induction k with
  | zero => exact localSmall hp (by decide)
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have hlin : 4*(k+2) ≤ 5*(k+1) := by omega
      have hc := Nat.pow_le_pow_left hlin 3
      simp only [mul_pow] at hc
      norm_num at hc
      have hstep : (k+2)^3 ≤ 2*(k+1)^3 := by omega
      calc
        (k+2)^3 ≤ 2*(k+1)^3 := hstep
        _ ≤ p*(k+1)^3 := Nat.mul_le_mul_right _ hp.two_le
        _ ≤ p*(C p * p^k) := Nat.mul_le_mul_left _ ih
        _ = C p * p^(k+1) := by rw [pow_succ]; ring
    · exact localSmall hp (by omega)

private theorem constProd (s : Finset ℕ) : (∏ p ∈ s, C p) ≤ 96 := by
  let small : Finset ℕ := {2,3,5,7}
  have he : (∏ p ∈ s ∩ small, C p) = ∏ p ∈ s, C p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hps hpi
    have h : p ∉ small := fun hp => hpi (Finset.mem_inter.mpr ⟨hps,hp⟩)
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at h
    simp [C, show p ≠ 2 by omega, show p ≠ 3 by omega, show ¬ (p = 5 ∨ p = 7) by omega]
  rw [← he]
  exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
    (fun p _ _ => C_pos p)).trans (show (∏ p ∈ small, C p) ≤ 96 by decide)

/-- Explicit global cubic bound for the positive-integer divisor count. -/
theorem tauCubeBound (n : ℕ) (hn : n ≠ 0) : (tau n)^3 ≤ 96*n := by
  have ht : tau n = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
    rw [tau, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp
  rw [ht, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (C p * p^(n.factorization p)) :=
      Finset.prod_le_prod' (fun _ hp => localBound (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors, C p)*n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ 96*n := Nat.mul_le_mul_right _ (constProd _)

private theorem tauPow {p : ℕ} (hp : p.Prime) (k : ℕ) : tau (p^k) = k+1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

private theorem tauProd {a b : ℕ} (hab : a.Coprime b) : tau (a*b) = tau a * tau b := by
  unfold tau
  rw [hab.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private theorem p663929729 : Nat.Prime 663929729 := by
  apply primePacked 663929729 3 [2, 2, 2, 2, 2, 2, 2, 7, 11, 31, 41, 53] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide

/-- Certified prime witness and matching divisor counts for exponent 8. -/
theorem tau8 : Nat.Prime 663929729 ∧ tau (663929729-1) = 2^8 ∧ tau (663929729+1) = 2^8 := by
  refine ⟨p663929729, ?_, ?_⟩
  · rw [show 663929729-1 = (((((2 ^ 7 * 7) * 11) * 31) * 41) * 53) by norm_num,
      tauProd (a := ((((2 ^ 7 * 7) * 11) * 31) * 41)) (b := 53) (by norm_num),
      tauProd (a := (((2 ^ 7 * 7) * 11) * 31)) (b := 41) (by norm_num),
      tauProd (a := ((2 ^ 7 * 7) * 11)) (b := 31) (by norm_num),
      tauProd (a := (2 ^ 7 * 7)) (b := 11) (by norm_num),
      tauProd (a := 2 ^ 7) (b := 7) (by norm_num)]
    norm_num [show tau 128 = 8 by simpa using tauPow (show Nat.Prime 2 by norm_num) 7,
      show tau 7 = 2 by simpa using tauPow (show Nat.Prime 7 by norm_num) 1,
      show tau 11 = 2 by simpa using tauPow (show Nat.Prime 11 by norm_num) 1,
      show tau 31 = 2 by simpa using tauPow (show Nat.Prime 31 by norm_num) 1,
      show tau 41 = 2 by simpa using tauPow (show Nat.Prime 41 by norm_num) 1,
      show tau 53 = 2 by simpa using tauPow (show Nat.Prime 53 by norm_num) 1]
  · rw [show 663929729+1 = ((((((2 * 3 ^ 3) * 5) * 17) * 19) * 23) * 331) by norm_num,
      tauProd (a := (((((2 * 3 ^ 3) * 5) * 17) * 19) * 23)) (b := 331) (by norm_num),
      tauProd (a := ((((2 * 3 ^ 3) * 5) * 17) * 19)) (b := 23) (by norm_num),
      tauProd (a := (((2 * 3 ^ 3) * 5) * 17)) (b := 19) (by norm_num),
      tauProd (a := ((2 * 3 ^ 3) * 5)) (b := 17) (by norm_num),
      tauProd (a := (2 * 3 ^ 3)) (b := 5) (by norm_num),
      tauProd (a := 2) (b := 3 ^ 3) (by norm_num)]
    norm_num [show tau 2 = 2 by simpa using tauPow (show Nat.Prime 2 by norm_num) 1,
      show tau 27 = 4 by simpa using tauPow (show Nat.Prime 3 by norm_num) 3,
      show tau 5 = 2 by simpa using tauPow (show Nat.Prime 5 by norm_num) 1,
      show tau 17 = 2 by simpa using tauPow (show Nat.Prime 17 by norm_num) 1,
      show tau 19 = 2 by simpa using tauPow (show Nat.Prime 19 by norm_num) 1,
      show tau 23 = 2 by simpa using tauPow (show Nat.Prime 23 by norm_num) 1,
      show tau 331 = 2 by simpa using tauPow (show Nat.Prime 331 by norm_num) 1]
private theorem p6132592231039 : Nat.Prime 6132592231039 := by
  apply primePacked 6132592231039 7 [2, 3, 3, 3, 3, 3, 3, 3, 7, 13, 29, 37, 83, 173] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide

/-- Certified prime witness and matching divisor counts for exponent 10. -/
theorem tau10 : Nat.Prime 6132592231039 ∧ tau (6132592231039-1) = 2^10 ∧ tau (6132592231039+1) = 2^10 := by
  refine ⟨p6132592231039, ?_, ?_⟩
  · rw [show 6132592231039-1 = (((((((2 * 3 ^ 7) * 7) * 13) * 29) * 37) * 83) * 173) by norm_num,
      tauProd (a := ((((((2 * 3 ^ 7) * 7) * 13) * 29) * 37) * 83)) (b := 173) (by norm_num),
      tauProd (a := (((((2 * 3 ^ 7) * 7) * 13) * 29) * 37)) (b := 83) (by norm_num),
      tauProd (a := ((((2 * 3 ^ 7) * 7) * 13) * 29)) (b := 37) (by norm_num),
      tauProd (a := (((2 * 3 ^ 7) * 7) * 13)) (b := 29) (by norm_num),
      tauProd (a := ((2 * 3 ^ 7) * 7)) (b := 13) (by norm_num),
      tauProd (a := (2 * 3 ^ 7)) (b := 7) (by norm_num),
      tauProd (a := 2) (b := 3 ^ 7) (by norm_num)]
    norm_num [show tau 2 = 2 by simpa using tauPow (show Nat.Prime 2 by norm_num) 1,
      show tau 2187 = 8 by simpa using tauPow (show Nat.Prime 3 by norm_num) 7,
      show tau 7 = 2 by simpa using tauPow (show Nat.Prime 7 by norm_num) 1,
      show tau 13 = 2 by simpa using tauPow (show Nat.Prime 13 by norm_num) 1,
      show tau 29 = 2 by simpa using tauPow (show Nat.Prime 29 by norm_num) 1,
      show tau 37 = 2 by simpa using tauPow (show Nat.Prime 37 by norm_num) 1,
      show tau 83 = 2 by simpa using tauPow (show Nat.Prime 83 by norm_num) 1,
      show tau 173 = 2 by simpa using tauPow (show Nat.Prime 173 by norm_num) 1]
  · rw [show 6132592231039+1 = (((((((2 ^ 7 * 5) * 11) * 19) * 31) * 79) * 97) * 193) by norm_num,
      tauProd (a := ((((((2 ^ 7 * 5) * 11) * 19) * 31) * 79) * 97)) (b := 193) (by norm_num),
      tauProd (a := (((((2 ^ 7 * 5) * 11) * 19) * 31) * 79)) (b := 97) (by norm_num),
      tauProd (a := ((((2 ^ 7 * 5) * 11) * 19) * 31)) (b := 79) (by norm_num),
      tauProd (a := (((2 ^ 7 * 5) * 11) * 19)) (b := 31) (by norm_num),
      tauProd (a := ((2 ^ 7 * 5) * 11)) (b := 19) (by norm_num),
      tauProd (a := (2 ^ 7 * 5)) (b := 11) (by norm_num),
      tauProd (a := 2 ^ 7) (b := 5) (by norm_num)]
    norm_num [show tau 128 = 8 by simpa using tauPow (show Nat.Prime 2 by norm_num) 7,
      show tau 5 = 2 by simpa using tauPow (show Nat.Prime 5 by norm_num) 1,
      show tau 11 = 2 by simpa using tauPow (show Nat.Prime 11 by norm_num) 1,
      show tau 19 = 2 by simpa using tauPow (show Nat.Prime 19 by norm_num) 1,
      show tau 31 = 2 by simpa using tauPow (show Nat.Prime 31 by norm_num) 1,
      show tau 79 = 2 by simpa using tauPow (show Nat.Prime 79 by norm_num) 1,
      show tau 97 = 2 by simpa using tauPow (show Nat.Prime 97 by norm_num) 1,
      show tau 193 = 2 by simpa using tauPow (show Nat.Prime 193 by norm_num) 1]
set_option maxRecDepth 4096 in
private theorem p246846832951283839 : Nat.Prime 246846832951283839 := by
  apply primePacked 246846832951283839 3 [2, 3, 3, 3, 7, 13, 17, 23, 29, 37, 89, 149, 9029] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide

/-- Certified prime witness and matching divisor counts for exponent 12. -/
theorem tau12 : Nat.Prime 246846832951283839 ∧ tau (246846832951283839-1) = 2^12 ∧ tau (246846832951283839+1) = 2^12 := by
  refine ⟨p246846832951283839, ?_, ?_⟩
  · rw [show 246846832951283839-1 = ((((((((((2 * 3 ^ 3) * 7) * 13) * 17) * 23) * 29) * 37) * 89) * 149) * 9029) by norm_num,
      tauProd (a := (((((((((2 * 3 ^ 3) * 7) * 13) * 17) * 23) * 29) * 37) * 89) * 149)) (b := 9029) (by norm_num),
      tauProd (a := ((((((((2 * 3 ^ 3) * 7) * 13) * 17) * 23) * 29) * 37) * 89)) (b := 149) (by norm_num),
      tauProd (a := (((((((2 * 3 ^ 3) * 7) * 13) * 17) * 23) * 29) * 37)) (b := 89) (by norm_num),
      tauProd (a := ((((((2 * 3 ^ 3) * 7) * 13) * 17) * 23) * 29)) (b := 37) (by norm_num),
      tauProd (a := (((((2 * 3 ^ 3) * 7) * 13) * 17) * 23)) (b := 29) (by norm_num),
      tauProd (a := ((((2 * 3 ^ 3) * 7) * 13) * 17)) (b := 23) (by norm_num),
      tauProd (a := (((2 * 3 ^ 3) * 7) * 13)) (b := 17) (by norm_num),
      tauProd (a := ((2 * 3 ^ 3) * 7)) (b := 13) (by norm_num),
      tauProd (a := (2 * 3 ^ 3)) (b := 7) (by norm_num),
      tauProd (a := 2) (b := 3 ^ 3) (by norm_num)]
    norm_num [show tau 2 = 2 by simpa using tauPow (show Nat.Prime 2 by norm_num) 1,
      show tau 27 = 4 by simpa using tauPow (show Nat.Prime 3 by norm_num) 3,
      show tau 7 = 2 by simpa using tauPow (show Nat.Prime 7 by norm_num) 1,
      show tau 13 = 2 by simpa using tauPow (show Nat.Prime 13 by norm_num) 1,
      show tau 17 = 2 by simpa using tauPow (show Nat.Prime 17 by norm_num) 1,
      show tau 23 = 2 by simpa using tauPow (show Nat.Prime 23 by norm_num) 1,
      show tau 29 = 2 by simpa using tauPow (show Nat.Prime 29 by norm_num) 1,
      show tau 37 = 2 by simpa using tauPow (show Nat.Prime 37 by norm_num) 1,
      show tau 89 = 2 by simpa using tauPow (show Nat.Prime 89 by norm_num) 1,
      show tau 149 = 2 by simpa using tauPow (show Nat.Prime 149 by norm_num) 1,
      show tau 9029 = 2 by simpa using tauPow (show Nat.Prime 9029 by norm_num) 1]
  · rw [show 246846832951283839+1 = (((((((((2 ^ 7 * 5) * 11) * 19) * 31) * 43) * 73) * 109) * 257) * 677) by norm_num,
      tauProd (a := ((((((((2 ^ 7 * 5) * 11) * 19) * 31) * 43) * 73) * 109) * 257)) (b := 677) (by norm_num),
      tauProd (a := (((((((2 ^ 7 * 5) * 11) * 19) * 31) * 43) * 73) * 109)) (b := 257) (by norm_num),
      tauProd (a := ((((((2 ^ 7 * 5) * 11) * 19) * 31) * 43) * 73)) (b := 109) (by norm_num),
      tauProd (a := (((((2 ^ 7 * 5) * 11) * 19) * 31) * 43)) (b := 73) (by norm_num),
      tauProd (a := ((((2 ^ 7 * 5) * 11) * 19) * 31)) (b := 43) (by norm_num),
      tauProd (a := (((2 ^ 7 * 5) * 11) * 19)) (b := 31) (by norm_num),
      tauProd (a := ((2 ^ 7 * 5) * 11)) (b := 19) (by norm_num),
      tauProd (a := (2 ^ 7 * 5)) (b := 11) (by norm_num),
      tauProd (a := 2 ^ 7) (b := 5) (by norm_num)]
    norm_num [show tau 128 = 8 by simpa using tauPow (show Nat.Prime 2 by norm_num) 7,
      show tau 5 = 2 by simpa using tauPow (show Nat.Prime 5 by norm_num) 1,
      show tau 11 = 2 by simpa using tauPow (show Nat.Prime 11 by norm_num) 1,
      show tau 19 = 2 by simpa using tauPow (show Nat.Prime 19 by norm_num) 1,
      show tau 31 = 2 by simpa using tauPow (show Nat.Prime 31 by norm_num) 1,
      show tau 43 = 2 by simpa using tauPow (show Nat.Prime 43 by norm_num) 1,
      show tau 73 = 2 by simpa using tauPow (show Nat.Prime 73 by norm_num) 1,
      show tau 109 = 2 by simpa using tauPow (show Nat.Prime 109 by norm_num) 1,
      show tau 257 = 2 by simpa using tauPow (show Nat.Prime 257 by norm_num) 1,
      show tau 677 = 2 by simpa using tauPow (show Nat.Prime 677 by norm_num) 1]

private theorem cubeMargin {n m : ℕ} (hm : 1 < m) (ht : 4 ≤ tau m)
    (he : tau (m-1) = (tau m)^n) : (4^n)^3 ≤ 96*(m-1) := by
  have h : 4^n ≤ tau (m-1) := by
    rw [he]
    exact Nat.pow_le_pow_left ht n
  exact (Nat.pow_le_pow_left h 3).trans (tauCubeBound (m-1) (by omega))

private def remaining (r : ℕ) : Prop :=
  ∀ n m : ℕ, 14 ≤ n → n % 4 = r →
    ¬ m.Prime → 4 ≤ tau m → 2^(4*n-2)+1 ≤ m →
    (4^n)^3 ≤ 96*(m-1) →
    tau (m-1) = (tau m)^n → tau (m+1) = (tau m)^n →
    ∃ p : ℕ, p < m ∧ p.Prime ∧ tau (p-1) = 2^n ∧ tau (p+1) = 2^n

/-- Remaining odd exponents congruent to zero modulo four. -/
def H1 : Prop := remaining 0

/-- Remaining odd exponents congruent to two modulo four. -/
def H2 : Prop := remaining 2

theorem main : H1 → H2 → OMA.R_oeis_a350132_R1.H2 := by
  intro h1 h2 n m hn hodd hnp ht hm he₁ he₂
  have hm' : 1 < m := by
    have h : 0 < (2 : ℕ)^(4*n-2) := by positivity
    omega
  have hc := cubeMargin hm' ht he₁
  by_cases h : n < 14
  · rcases (show n = 8 ∨ n = 10 ∨ n = 12 by omega) with rfl | rfl | rfl
    · have hw := tau8
      norm_num at hc
      exact ⟨663929729, by omega, hw⟩
    · have hw := tau10
      norm_num at hc
      exact ⟨6132592231039, by omega, hw⟩
    · have hw := tau12
      norm_num at hc
      exact ⟨246846832951283839, by omega, hw⟩
  · rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with hr | hr
    · exact h1 n m (by omega) hr hnp ht hm hc he₁ he₂
    · exact h2 n m (by omega) hr hnp ht hm hc he₁ he₂

end OMA.R_oeis_a350132_R1_H2_R1
