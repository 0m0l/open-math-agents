import OMAReductions.R_oeis_a069056_R1

-- Credit: @rongou
-- uses note #815603
-- uses note #815617
-- The product formula and prime-support argument are from @1-13rm0d.
namespace OMA.R_oeis_a069056_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a069056

lemma S_eq_F (c n : ℕ) :
    S c n = ((((pow c : ArithmeticFunction ℕ) : ArithmeticFunction ℤ).pmul moebius) *
      ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) n := by
  rw [coe_mul_zeta_apply, S]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [pmul_apply, natCoe_apply, pow_apply, if_neg (by tauto)]
  push_cast
  ring

lemma F_mult (c : ℕ) :
    IsMultiplicative ((((pow c : ArithmeticFunction ℕ) : ArithmeticFunction ℤ).pmul moebius) *
      ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) :=
  (isMultiplicative_pow.natCast.pmul isMultiplicative_moebius).mul isMultiplicative_zeta.natCast

/-- `S c (p ^ k) = 1 - p ^ c` for a prime `p` and `k ≥ 1`. -/
lemma S_prime_pow {c p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    S c (p ^ k) = 1 - (p : ℤ) ^ c := by
  unfold S
  rw [Nat.sum_divisors_prime_pow hp]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range j,
      (((p ^ (i + 1 + 1) : ℕ) : ℤ)) ^ c * moebius (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero hz, moebius_apply_prime_pow hp (by omega)]
  simp
  ring

/-- Product formula: `S c n = ∏_{p ∣ n} (1 - p ^ c)`. -/
lemma S_eq_prod (c : ℕ) {n : ℕ} (hn : n ≠ 0) :
    S c n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c) := by
  rw [S_eq_F, (F_mult c).multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn).1 (Nat.dvd_of_mem_primeFactors hp)
  rw [← S_eq_F, S_prime_pow hpp hk]

lemma closure {c n p q : ℕ} (hn : n ≠ 0) (h : S c n ∣ (n : ℤ) ^ c)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hqp : (q : ℤ) ∣ (p : ℤ) ^ c - 1) :
    q ∣ n := by
  have h1 : (1 - (p : ℤ) ^ c) ∣ S c n := by
    rw [S_eq_prod c hn]
    exact Finset.dvd_prod_of_mem _ hp
  have h2 : (q : ℤ) ∣ (n : ℤ) ^ c := by
    refine dvd_trans ?_ (h1.trans h)
    rw [show (1 : ℤ) - (p : ℤ) ^ c = -((p : ℤ) ^ c - 1) by ring]
    exact (dvd_neg).2 hqp
  have h3 : q ∣ n ^ c := by exact_mod_cast h2
  exact hq.dvd_of_dvd_pow h3

private lemma four_or_odd_prime {c : ℕ} (hc : 2 < c) :
    4 ∣ c ∨ ∃ l, l.Prime ∧ 2 < l ∧ l ∣ c := by
  by_cases h4 : 4 ∣ c
  · exact Or.inl h4
  right
  have odd_factor (t : ℕ) (ht : 1 < t) (hodd : ¬ 2 ∣ t) :
      ∃ l, l.Prime ∧ 2 < l ∧ l ∣ t := by
    obtain ⟨l, hl, hlt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hne : l ≠ 2 := by rintro rfl; exact hodd hlt
    exact ⟨l, hl, lt_of_le_of_ne hl.two_le (Ne.symm hne), hlt⟩
  by_cases h2 : 2 ∣ c
  · obtain ⟨k, hk⟩ := h2
    obtain ⟨l, hl, hlarge, hlk⟩ := odd_factor k (by omega) (by omega)
    exact ⟨l, hl, hlarge, hlk.trans (hk ▸ dvd_mul_left k 2)⟩
  · exact odd_factor c (by omega) h2

private lemma prime_exponent_support {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) {P : Finset ℕ}
    (h2 : 2 ∈ P) (closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ l - 1 → q ∈ P) :
    l ∈ P ∧ ∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1 := by
  have hlarge : (2 : ℕ) ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ l - 1 ≠ 1)
  have hqP := closed 2 h2 q hq hqd
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact l.Prime := ⟨hl⟩
  have hmod := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 ^ l)).2 hqd).symm
  have hpow : (2 : ZMod q) ^ l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (2 ^ l) 1 q).2 hmod
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    exact one_ne_zero (show (1 : ZMod q) = 0 by linear_combination h)
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro h
    simp [h, hl.ne_zero] at hpow
  have horder : orderOf (2 : ZMod q) = l := orderOf_eq_prime hpow hne
  have hlq : l ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have hle := Nat.le_of_dvd (by have := hq.one_lt; omega : 0 < q - 1) hlq
  exact ⟨closed q hqP l hl (hlq.trans (Nat.sub_one_dvd_pow_sub_one q l)), q, hqP, by omega, hqd⟩

/-- The cubic exponent forces 2, 7, 3, and 19 into the support. -/
def H1 : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ({2, 3, 7, 19} : Finset ℕ) ⊆ P →
    ¬ ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ 3 - 1 → q ∈ P

/-- The quartic exponent forces 2, 3, 5, 13, and 17 into the support. -/
def H2 : Prop := ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ({2, 3, 5, 13, 17} : Finset ℕ) ⊆ P →
    ¬ ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ 4 - 1 → q ∈ P

/-- For a remaining prime exponent l, the support also contains l and a larger
    prime divisor of the Mersenne number at l. -/
def H3 : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    2 ∈ P → l ∈ P → (∃ q ∈ P, l < q ∧ q ∣ 2 ^ l - 1) →
    ¬ ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ l - 1 → q ∈ P

theorem main : H1 → H2 → H3 → OMA.R_oeis_a069056_R1.H2 := by
  intro cubic quartic other c n hc hn h4 _ hS
  have hn0 : n ≠ 0 := by omega
  have primes : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 4).trans h4, hn0⟩
  have closed (d : ℕ) (hd : d ∣ c) (p : ℕ) (hp : p ∈ n.primeFactors) (q : ℕ)
      (hq : q.Prime) (hqp : q ∣ p ^ d - 1) : q ∈ n.primeFactors := by
    have hqc := hqp.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd)
    have hpos : 0 < p ^ c := pow_pos (primes p hp).pos _
    have hqi : (q : ℤ) ∣ (p : ℤ) ^ c - 1 := by
      have hcast := Int.natCast_dvd_natCast.mpr hqc
      simpa [Nat.cast_sub (by omega : 1 ≤ p ^ c)] using hcast
    exact Nat.mem_primeFactors.mpr ⟨hq, closure hn0 hS hp hq hqi, hn0⟩
  rcases four_or_odd_prime hc with hfour | ⟨l, hl, hlarge, hdiv⟩
  · have step := closed 4 hfour
    have h3 := step 2 h2 3 (by decide) (by decide)
    have h5 := step 2 h2 5 (by decide) (by decide)
    have h13 := step 5 h5 13 (by decide) (by decide)
    have h17 := step 13 h13 17 (by decide) (by decide)
    apply quartic _ primes ?_ step
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have step := closed l hdiv
    by_cases hthree : l = 3
    · subst l
      have h7 := step 2 h2 7 (by decide) (by decide)
      have h3 := step 7 h7 3 (by decide) (by decide)
      have h19 := step 7 h7 19 (by decide) (by decide)
      apply cubic _ primes ?_ step
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    · have hne4 : l ≠ 4 := by rintro rfl; norm_num at hl
      have h5 : 5 ≤ l := by omega
      obtain ⟨hlP, hq⟩ := prime_exponent_support hl h5 h2 step
      exact other l hl h5 _ primes h2 hlP hq step

end OMA.R_oeis_a069056_R1_H2_R1
