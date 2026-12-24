import OMAReductions.R_oeis_a372916_R1_H2_R1

-- Step oeis-a372916.R1.H2.R1.H4: hypothesis H4 of reduction oeis-a372916.R1.H2.R1
-- Prime p >= 37 dividing n: b=1, s=p. Otherwise n is 31-smooth: prime-power and a few
-- composite divisor certificates, residual exponent vectors checked by decide.

namespace OMA.A372916H4

open ArithmeticFunction

theorem sig_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∑ d ∈ (2*(1*p)).divisors, d = 3*(p+1) := by
  rw [one_mul, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2)), sigma_one_apply, sigma_one_apply,
    Nat.Prime.sum_divisors Nat.prime_two, Nat.Prime.sum_divisors hp]
  try ring

theorem cert (n b s u k : ℕ) (hn : n ≠ 0) (hq : b*s ∣ n) (hb : 0 < b) (hs : 0 < s)
    (hk : 0 < k) (hks : k < s) (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) (huk : u ∣ k)
    (hcop : Nat.Coprime u n) (h6 : 6 ∣ b*k*(n/(b*s)))
    (hS : 53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d)) :
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  obtain ⟨v, rfl⟩ := hq
  have hbs : 0 < b*s := Nat.mul_pos hb hs
  refine ⟨b, s, v, u, k, rfl, hb, hs, ?_, hk, hks, hu, huk, hcop, ?_, ?_, hS⟩
  · rcases Nat.eq_zero_or_pos v with h | h
    · subst h; simp at hn
    · exact h
  · rwa [Nat.mul_div_cancel_left _ hbs] at h6
  · exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
      ⟨1, Nat.one_mem_divisors.2 (by omega)⟩

theorem certE (n b s k : ℕ) (hn : n ≠ 0) (h2 : 2 ∣ n) (h3 : ¬ 3 ∣ n) (hq : b*s ∣ n)
    (hb : 0 < b) (hs : 0 < s) (hk : 0 < k) (hks : k < s) (hk3 : 3 ∣ k)
    (hpar : 2 ∣ b*k ∨ ¬ 2 ∣ b*s)
    (hS : 53*s*3*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*3)).divisors, d)) :
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hq' := hq
  obtain ⟨v, rfl⟩ := hq'
  have hbs : 0 < b*s := Nat.mul_pos hb hs
  refine cert _ b s 3 k hn hq hb hs hk hks (by simp) hk3
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3) ?_ hS
  rw [Nat.mul_div_cancel_left _ hbs]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
  · rcases hpar with h | h
    · exact Dvd.dvd.mul_right h v
    · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h' | h'
      · exact absurd h' h
      · exact Dvd.dvd.mul_left h' _
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hk3 b) v

theorem certO (n b s u k : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) (h3 : 3 ∣ n) (hq : b*s ∣ n)
    (hb : 0 < b) (hs : 0 < s) (hk : 0 < k) (hks : k < s) (hu : u ∈ ([2,4,8,16] : List ℕ))
    (huk : u ∣ k) (hk2 : 2 ∣ k) (hpar : 3 ∣ b*k ∨ ¬ 3 ∣ b*s)
    (hS : 53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d)) :
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hq' := hq
  obtain ⟨v, rfl⟩ := hq'
  have hbs : 0 < b*s := Nat.mul_pos hb hs
  have c2 : Nat.Coprime 2 (b*s*v) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
  have c16 : Nat.Coprime (2^4) (b*s*v) := Nat.Coprime.pow_left 4 c2
  have hu16 : u ∣ 2^4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num
  refine cert _ b s u k hn hq hb hs hk hks ?_ huk (Nat.Coprime.coprime_dvd_left hu16 c16) ?_ hS
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  rw [Nat.mul_div_cancel_left _ hbs]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hk2 b) v
  · rcases hpar with h | h
    · exact Dvd.dvd.mul_right h v
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h' | h'
      · exact absurd h' h
      · exact Dvd.dvd.mul_left h' _

theorem certC (n b s u k : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (hq : b*s ∣ n)
    (hb : 0 < b) (hs : 0 < s) (hk : 0 < k) (hks : k < s) (hu : u ∈ ([2,3,4,6,8,16] : List ℕ))
    (huk : u ∣ k) (hk6 : 6 ∣ k)
    (hS : 53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d)) :
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hq' := hq
  obtain ⟨v, rfl⟩ := hq'
  have hbs : 0 < b*s := Nat.mul_pos hb hs
  have c2 : Nat.Coprime 2 (b*s*v) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
  have c3 : Nat.Coprime 3 (b*s*v) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have c48 : Nat.Coprime (2^4*3) (b*s*v) := Nat.Coprime.mul_left (Nat.Coprime.pow_left 4 c2) c3
  have hu48 : u ∣ 2^4*3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine cert _ b s u k hn hq hb hs hk hks hu huk (Nat.Coprime.coprime_dvd_left hu48 c48) ?_ hS
  rw [Nat.mul_div_cancel_left _ hbs]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hk6 b) v

theorem bigE (n p : ℕ) (hn : n ≠ 0) (h2 : 2 ∣ n) (h3 : ¬ 3 ∣ n) (hp : p.Prime) (h37 : 37 ≤ p)
    (hpn : p ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp2 : p ≠ 2 := by omega
  have hodd : ¬ 2 ∣ 1*p := by
    rw [one_mul]; intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    omega
  have hk : 3*(p/3) + 2 ≥ p := by omega
  refine certE n 1 p (3*(p/3)) hn h2 h3 (by simpa using hpn) (by norm_num) (by omega) (by omega)
    (by omega) (Dvd.intro _ rfl) (Or.inr hodd) ?_
  have e3 : ∑ d ∈ Nat.divisors (2*(1*3)), d = 12 := by decide +kernel
  rw [sig_prime hp hp2, e3]
  have : 35 ≤ 3*(p/3) := by omega
  nlinarith

theorem bigO (n p : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) (h3 : 3 ∣ n) (hp : p.Prime) (h37 : 37 ≤ p)
    (hpn : p ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hp2 : p % 2 = 1 := by
    have : ¬ 2 ∣ p := fun h => h2 (dvd_trans h hpn)
    omega
  have hp3 : ¬ 3 ∣ 1*p := by
    rw [one_mul]; intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  refine certO n 1 p 2 (p-1) hn h2 h3 (by simpa using hpn) (by norm_num) (by omega) (by omega)
    (by omega) (by simp) (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    (Or.inr hp3) ?_
  have e2 : ∑ d ∈ Nat.divisors (2*(1*2)), d = 7 := by decide +kernel
  rw [sig_prime hp (by omega), e2]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

theorem bigC (n p : ℕ) (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (hp : p.Prime) (h37 : 37 ≤ p)
    (hpn : p ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  have hp6 : p % 6 ≠ 0 := by
    intro h
    exact h2 (dvd_trans (dvd_trans (by norm_num : (2:ℕ) ∣ 6) (Nat.dvd_of_mod_eq_zero h)) hpn)
  have hk : 6*(p/6) + 5 ≥ p := by omega
  refine certC n 1 p 6 (6*(p/6)) hn h2 h3 (by simpa using hpn) (by norm_num) (by omega) (by omega)
    (by omega) (by simp) (Dvd.intro _ rfl) (Dvd.intro _ rfl) ?_
  have e6 : ∑ d ∈ Nat.divisors (2*(1*6)), d = 28 := by decide +kernel
  rw [sig_prime hp (by omega), e6]
  have : 32 ≤ 6*(p/6) := by omega
  nlinarith

theorem smooth_repr (n : ℕ) (hn : n ≠ 0) (hbig : ∀ p, p.Prime → 37 ≤ p → ¬ p ∣ n) :
    n = 2^(n.factorization 2) * 3^(n.factorization 3) * 5^(n.factorization 5) *
      7^(n.factorization 7) * 11^(n.factorization 11) * 13^(n.factorization 13) *
      17^(n.factorization 17) * 19^(n.factorization 19) * 23^(n.factorization 23) *
      29^(n.factorization 29) * 31^(n.factorization 31) := by
  have hsub : n.primeFactors ⊆ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have : p < 37 := by
      by_contra h
      exact hbig p pp (by omega) hd
    interval_cases p <;> first | decide | (exfalso; norm_num at pp)
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [Finset.prod_subset hsub (fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero])]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

theorem fbound (n p E q : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hq : q = p^(E+1)) (h : ¬ q ∣ n) :
    n.factorization p < E+1 := by
  subst hq
  by_contra h'
  exact h ((hp.pow_dvd_iff_le_factorization hn).2 (by omega))

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem caseE (n : ℕ) (hn : n ≠ 0) (hn5 : 5000000 ≤ n) (h2 : 2 ∣ n) (h3 : ¬ 3 ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  by_cases hbig : ∃ p, p.Prime ∧ 37 ≤ p ∧ p ∣ n
  · obtain ⟨p, hp, h37, hpn⟩ := hbig
    exact bigE n p hn h2 h3 hp h37 hpn
  push_neg at hbig
  by_cases h64 : 64 ∣ n
  · exact certE n 4 16 15 hn h2 h3 (by norm_num; exact h64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h125 : 125 ∣ n
  · exact certE n 5 25 24 hn h2 h3 (by norm_num; exact h125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h49 : 49 ∣ n
  · exact certE n 1 49 48 hn h2 h3 (by norm_num; exact h49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h121 : 121 ∣ n
  · exact certE n 1 121 120 hn h2 h3 (by norm_num; exact h121) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h169 : 169 ∣ n
  · exact certE n 1 169 168 hn h2 h3 (by norm_num; exact h169) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h289 : 289 ∣ n
  · exact certE n 1 289 288 hn h2 h3 (by norm_num; exact h289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h19 : 19 ∣ n
  · exact certE n 1 19 18 hn h2 h3 (by norm_num; exact h19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h23 : 23 ∣ n
  · exact certE n 1 23 21 hn h2 h3 (by norm_num; exact h23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  by_cases h29 : 29 ∣ n
  · exact certE n 1 29 27 hn h2 h3 (by norm_num; exact h29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  by_cases h31 : 31 ∣ n
  · exact certE n 1 31 30 hn h2 h3 (by norm_num; exact h31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  have b2 := fbound n 2 5 64 hn (by norm_num) (by norm_num) h64
  have b3 := fbound n 3 0 3 hn (by norm_num) (by norm_num) h3
  have b5 := fbound n 5 2 125 hn (by norm_num) (by norm_num) h125
  have b7 := fbound n 7 1 49 hn (by norm_num) (by norm_num) h49
  have b11 := fbound n 11 1 121 hn (by norm_num) (by norm_num) h121
  have b13 := fbound n 13 1 169 hn (by norm_num) (by norm_num) h169
  have b17 := fbound n 17 1 289 hn (by norm_num) (by norm_num) h289
  have b19 := fbound n 19 0 19 hn (by norm_num) (by norm_num) h19
  have b23 := fbound n 23 0 23 hn (by norm_num) (by norm_num) h23
  have b29 := fbound n 29 0 29 hn (by norm_num) (by norm_num) h29
  have b31 := fbound n 31 0 31 hn (by norm_num) (by norm_num) h31
  have hrep := smooth_repr n hn (fun p hp h37 hpn => hbig p hp h37 hpn)
  have key : ∀ e2 < (6:ℕ), ∀ e3 < (1:ℕ), ∀ e5 < (3:ℕ), ∀ e7 < (2:ℕ), ∀ e11 < (2:ℕ), ∀ e13 < (2:ℕ), ∀ e17 < (2:ℕ), ∀ e19 < (1:ℕ), ∀ e23 < (1:ℕ), ∀ e29 < (1:ℕ), ∀ e31 < (1:ℕ), 1 ≤ e2 → 5000000 ≤ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 → ∃ q ∈ ([68] : List ℕ), q ∣ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 := by
    decide +kernel
  obtain ⟨q, hq, hqd⟩ := key (n.factorization 2) b2 (n.factorization 3) b3 (n.factorization 5) b5 (n.factorization 7) b7 (n.factorization 11) b11 (n.factorization 13) b13 (n.factorization 17) b17 (n.factorization 19) b19 (n.factorization 23) b23 (n.factorization 29) b29 (n.factorization 31) b31 (by have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn).1 h2; omega) (hrep ▸ hn5)
  rw [← hrep] at hqd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · have h68 := hqd
    exact certE n 2 34 33 hn h2 h3 (by norm_num; exact h68) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem caseO (n : ℕ) (hn : n ≠ 0) (hn5 : 5000000 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : 3 ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  by_cases hbig : ∃ p, p.Prime ∧ 37 ≤ p ∧ p ∣ n
  · obtain ⟨p, hp, h37, hpn⟩ := hbig
    exact bigO n p hn h2 h3 hp h37 hpn
  push_neg at hbig
  by_cases h243 : 243 ∣ n
  · exact certO n 3 81 4 80 hn h2 h3 (by norm_num; exact h243) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h125 : 125 ∣ n
  · exact certO n 5 25 4 24 hn h2 h3 (by norm_num; exact h125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h49 : 49 ∣ n
  · exact certO n 1 49 8 48 hn h2 h3 (by norm_num; exact h49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h121 : 121 ∣ n
  · exact certO n 1 121 4 120 hn h2 h3 (by norm_num; exact h121) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h169 : 169 ∣ n
  · exact certO n 1 169 2 168 hn h2 h3 (by norm_num; exact h169) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h17 : 17 ∣ n
  · exact certO n 1 17 8 16 hn h2 h3 (by norm_num; exact h17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  by_cases h361 : 361 ∣ n
  · exact certO n 1 361 2 360 hn h2 h3 (by norm_num; exact h361) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h529 : 529 ∣ n
  · exact certO n 1 529 2 528 hn h2 h3 (by norm_num; exact h529) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  by_cases h29 : 29 ∣ n
  · exact certO n 1 29 4 28 hn h2 h3 (by norm_num; exact h29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  by_cases h961 : 961 ∣ n
  · exact certO n 1 961 2 960 hn h2 h3 (by norm_num; exact h961) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  have b2 := fbound n 2 0 2 hn (by norm_num) (by norm_num) h2
  have b3 := fbound n 3 4 243 hn (by norm_num) (by norm_num) h243
  have b5 := fbound n 5 2 125 hn (by norm_num) (by norm_num) h125
  have b7 := fbound n 7 1 49 hn (by norm_num) (by norm_num) h49
  have b11 := fbound n 11 1 121 hn (by norm_num) (by norm_num) h121
  have b13 := fbound n 13 1 169 hn (by norm_num) (by norm_num) h169
  have b17 := fbound n 17 0 17 hn (by norm_num) (by norm_num) h17
  have b19 := fbound n 19 1 361 hn (by norm_num) (by norm_num) h361
  have b23 := fbound n 23 1 529 hn (by norm_num) (by norm_num) h529
  have b29 := fbound n 29 0 29 hn (by norm_num) (by norm_num) h29
  have b31 := fbound n 31 1 961 hn (by norm_num) (by norm_num) h961
  have hrep := smooth_repr n hn (fun p hp h37 hpn => hbig p hp h37 hpn)
  have key : ∀ e2 < (1:ℕ), ∀ e3 < (5:ℕ), ∀ e5 < (3:ℕ), ∀ e7 < (2:ℕ), ∀ e11 < (2:ℕ), ∀ e13 < (2:ℕ), ∀ e17 < (1:ℕ), ∀ e19 < (2:ℕ), ∀ e23 < (2:ℕ), ∀ e29 < (1:ℕ), ∀ e31 < (2:ℕ), 1 ≤ e3 → 5000000 ≤ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 → ∃ q ∈ ([279,437,325,161,209] : List ℕ), q ∣ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 := by
    decide +kernel
  obtain ⟨q, hq, hqd⟩ := key (n.factorization 2) b2 (n.factorization 3) b3 (n.factorization 5) b5 (n.factorization 7) b7 (n.factorization 11) b11 (n.factorization 13) b13 (n.factorization 17) b17 (n.factorization 19) b19 (n.factorization 23) b23 (n.factorization 29) b29 (n.factorization 31) b31 (by have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hn).1 h3; omega) (hrep ▸ hn5)
  rw [← hrep] at hqd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have h279 := hqd
    exact certO n 3 93 4 92 hn h2 h3 (by norm_num; exact h279) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · have h437 := hqd
    exact certO n 1 437 4 436 hn h2 h3 (by norm_num; exact h437) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · have h325 := hqd
    exact certO n 5 65 4 64 hn h2 h3 (by norm_num; exact h325) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · have h161 := hqd
    exact certO n 1 161 8 160 hn h2 h3 (by norm_num; exact h161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · have h209 := hqd
    exact certO n 1 209 4 208 hn h2 h3 (by norm_num; exact h209) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem caseC (n : ℕ) (hn : n ≠ 0) (hn5 : 5000000 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < (∑ d ∈ (2*(b*s)).divisors, d) ∧
      53*s*u*(∑ d ∈ (2*(b*s)).divisors, d) ≤ 50*k^2*(∑ d ∈ (2*(b*u)).divisors, d) := by
  by_cases hbig : ∃ p, p.Prime ∧ 37 ≤ p ∧ p ∣ n
  · obtain ⟨p, hp, h37, hpn⟩ := hbig
    exact bigC n p hn h2 h3 hp h37 hpn
  push_neg at hbig
  by_cases h25 : 25 ∣ n
  · exact certC n 1 25 6 24 hn h2 h3 (by norm_num; exact h25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h49 : 49 ∣ n
  · exact certC n 1 49 3 48 hn h2 h3 (by norm_num; exact h49) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h121 : 121 ∣ n
  · exact certC n 1 121 3 120 hn h2 h3 (by norm_num; exact h121) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h13 : 13 ∣ n
  · exact certC n 1 13 6 12 hn h2 h3 (by norm_num; exact h13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h289 : 289 ∣ n
  · exact certC n 1 289 2 288 hn h2 h3 (by norm_num; exact h289) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h19 : 19 ∣ n
  · exact certC n 1 19 3 18 hn h2 h3 (by norm_num; exact h19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h529 : 529 ∣ n
  · exact certC n 1 529 2 528 hn h2 h3 (by norm_num; exact h529) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h841 : 841 ∣ n
  · exact certC n 1 841 2 840 hn h2 h3 (by norm_num; exact h841) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  by_cases h31 : 31 ∣ n
  · exact certC n 1 31 3 30 hn h2 h3 (by norm_num; exact h31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num) (by norm_num) (by decide +kernel)
  have b2 := fbound n 2 0 2 hn (by norm_num) (by norm_num) h2
  have b3 := fbound n 3 0 3 hn (by norm_num) (by norm_num) h3
  have b5 := fbound n 5 1 25 hn (by norm_num) (by norm_num) h25
  have b7 := fbound n 7 1 49 hn (by norm_num) (by norm_num) h49
  have b11 := fbound n 11 1 121 hn (by norm_num) (by norm_num) h121
  have b13 := fbound n 13 0 13 hn (by norm_num) (by norm_num) h13
  have b17 := fbound n 17 1 289 hn (by norm_num) (by norm_num) h289
  have b19 := fbound n 19 0 19 hn (by norm_num) (by norm_num) h19
  have b23 := fbound n 23 1 529 hn (by norm_num) (by norm_num) h529
  have b29 := fbound n 29 1 841 hn (by norm_num) (by norm_num) h841
  have b31 := fbound n 31 0 31 hn (by norm_num) (by norm_num) h31
  have hrep := smooth_repr n hn (fun p hp h37 hpn => hbig p hp h37 hpn)
  have key : ∀ e2 < (1:ℕ), ∀ e3 < (1:ℕ), ∀ e5 < (2:ℕ), ∀ e7 < (2:ℕ), ∀ e11 < (2:ℕ), ∀ e13 < (1:ℕ), ∀ e17 < (2:ℕ), ∀ e19 < (1:ℕ), ∀ e23 < (2:ℕ), ∀ e29 < (2:ℕ), ∀ e31 < (1:ℕ), 5000000 ≤ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 → ∃ q ∈ ([] : List ℕ), q ∣ 2^e2*3^e3*5^e5*7^e7*11^e11*13^e13*17^e17*19^e19*23^e23*29^e29*31^e31 := by
    decide +kernel
  obtain ⟨q, hq, hqd⟩ := key (n.factorization 2) b2 (n.factorization 3) b3 (n.factorization 5) b5 (n.factorization 7) b7 (n.factorization 11) b11 (n.factorization 13) b13 (n.factorization 17) b17 (n.factorization 19) b19 (n.factorization 23) b23 (n.factorization 29) b29 (n.factorization 31) b31 (hrep ▸ hn5)
  rw [← hrep] at hqd
  simp at hq

end OMA.A372916H4

theorem OMA.solution : OMA.R_oeis_a372916_R1_H2_R1.H4 := by
  unfold OMA.R_oeis_a372916_R1_H2_R1.H4
  intro S n hn h6
  have hn0 : n ≠ 0 := by omega
  by_cases h2 : 2 ∣ n
  · have h3 : ¬ 3 ∣ n := fun h3 => h6 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3)
    exact OMA.A372916H4.caseE n hn0 hn h2 h3
  · by_cases h3 : 3 ∣ n
    · exact OMA.A372916H4.caseO n hn0 hn h2 h3
    · exact OMA.A372916H4.caseC n hn0 hn h2 h3
