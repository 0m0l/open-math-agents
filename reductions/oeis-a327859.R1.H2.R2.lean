import OMAReductions.R_oeis_a327859_R1

-- Credit: @ilpoli

/-!
# The first nonzero primorial digit of the arithmetic derivative

A hypothetical counterexample has a simple prime factor at the position of
its first nonzero digit. That digit is one, fixing a congruence for both the
derivative and the input quotient. Squarefreeness and parity rule out that
position being the largest prime divisor. A high derivative independently
forces a large prime divisor of the input.
-/
open scoped BigOperators
open OMA.S_oeis_a327859

namespace OMA.R_oeis_a327859_R1_H2_R2

private theorem nth_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private noncomputable def place : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, i + 1 => Nat.nth Nat.Prime k * place (k + 1) i

/-- In primorial base, the first nonzero digit picks out a prime
that divides the exponential but does not divide the original input. -/
private theorem first_digit_prime {f k m : ℕ} (hm : 0 < m) (hf : m ≤ f) :
    ∃ j v : ℕ, k ≤ j ∧ m = place k (j - k) * v ∧
      0 < v % Nat.nth Nat.Prime j ∧
      (Nat.nth Nat.Prime j) ^ (v % Nat.nth Nat.Prime j) ∣ expAux f k m ∧
      (¬ (Nat.nth Nat.Prime j) ∣ m) ∧
      ∀ i : ℕ, k ≤ i → i < j → (Nat.nth Nat.Prime i) ∣ m := by
  induction f generalizing k m with
  | zero => omega
  | succ f ih =>
    let p := Nat.nth Nat.Prime k
    have hp : p.Prime := nth_prime k
    rw [expAux, if_neg hm.ne']
    change ∃ j v : ℕ, k ≤ j ∧ m = place k (j - k) * v ∧
      0 < v % Nat.nth Nat.Prime j ∧
      (Nat.nth Nat.Prime j) ^ (v % Nat.nth Nat.Prime j) ∣
        p ^ (m % p) * expAux f (k + 1) (m / p) ∧
      (¬ (Nat.nth Nat.Prime j) ∣ m) ∧
      ∀ i : ℕ, k ≤ i → i < j → (Nat.nth Nat.Prime i) ∣ m
    by_cases h : p ∣ m
    · have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm h) hp.pos
      have hlt : m / p < m := Nat.div_lt_self hm hp.one_lt
      obtain ⟨j, v, hj, hmquot, hv, hjdiv, hjndiv, hall⟩ :=
        ih (k := k + 1) hq (by omega)
      have hprime : (Nat.nth Nat.Prime j).Prime := nth_prime j
      have hpk : p < Nat.nth Nat.Prime j :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' h).symm
      refine ⟨j, v, by omega, ?_, hv, dvd_mul_of_dvd_right hjdiv _, ?_, ?_⟩
      · calc
          m = p * (m / p) := hm_eq
          _ = p * (place (k + 1) (j - (k + 1)) * v) := congrArg (p * ·) hmquot
          _ = _ := by
            rw [show j - k = (j - (k + 1)) + 1 by omega, place, mul_assoc]
      · intro hd
        have hprod : Nat.nth Nat.Prime j ∣ p * (m / p) := hm_eq ▸ hd
        rcases hprime.dvd_mul.mp hprod with hpdiv | hquot
        · exact (not_le_of_gt hpk) (Nat.le_of_dvd hp.pos hpdiv)
        · exact hjndiv hquot
      · intro i hki hij
        by_cases hi : i = k
        · simpa [hi, p] using h
        · have hquot : m / p ∣ m := by
            conv_rhs => rw [hm_eq]
            exact dvd_mul_left _ p
          exact (hall i (by omega) hij).trans hquot
    · have hrem : m % p ≠ 0 := fun hrem ↦ h (Nat.dvd_of_mod_eq_zero hrem)
      refine ⟨k, m, le_rfl, ?_, Nat.pos_of_ne_zero hrem, dvd_mul_right _ _, h,
        fun i hki hik ↦ (not_lt_of_ge hki hik).elim⟩
      simp [place]

private theorem arithDeriv_pos {n : ℕ} (hn : 1 < n) : 0 < arithDeriv n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  have hpq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
  have he : 0 < n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using hpd)
  unfold arithDeriv
  exact (Nat.mul_pos hpq he).trans_le
    (Finset.single_le_sum (f := fun q ↦ n / q * n.factorization q)
      (fun q _ ↦ Nat.zero_le _) hmem)

theorem square_divisor_divides_derivative {n p : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p ∣ arithDeriv n := by
  unfold arithDeriv
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨hqprime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hpd : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans h
  have hpq : p * q ∣ n := by
    by_cases hpq : p = q
    · subst q
      simpa only [pow_two] using h
    · exact (Nat.coprime_primes hp hqprime).mpr hpq |>.mul_dvd_of_dvd_of_dvd hpd hqd
  exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd hqd).mpr (by simpa only [mul_comm] using hpq)) _

private theorem derivative_mod_simple_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (he : n.factorization p = 1) :
    arithDeriv n % p = (n / p) % p := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  have hrest : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q * n.factorization q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hprod := ((Nat.coprime_primes hqp hp).mpr hne).mul_dvd_of_dvd_of_dvd hqd hpn
    exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd hqd).mpr hprod) _
  unfold arithDeriv
  rw [← Finset.sum_erase_add _ _ hmem, he, mul_one, Nat.add_mod, Nat.mod_eq_zero_of_dvd hrest,
    zero_add, Nat.mod_mod]

/-- A hypothetical divisor must contain a prime occurring just once in the input.
Every preceding prime in primorial order divides the arithmetic derivative. -/
theorem simple_prime_of_divisible {n : ℕ} (hn : 1 < n) (h : a n ∣ n) :
    ∃ j : ℕ, n.factorization (Nat.nth Nat.Prime j) = 1 ∧
      let p := Nat.nth Nat.Prime j
      p ∣ a n ∧ (arithDeriv n) % (place 0 j * p) = place 0 j ∧
      (n / p) % p = place 0 j % p ∧
      ∀ i < j, (Nat.nth Nat.Prime i) ∣ arithDeriv n := by
  let m := arithDeriv n
  have hm : 0 < m := arithDeriv_pos hn
  obtain ⟨j, v, _, hmv, hv, hjdiv, hjndiv, hi⟩ := first_digit_prime (k := 0) hm (le_refl m)
  let p := Nat.nth Nat.Prime j
  have hp : p.Prime := nth_prime j
  have hpa : p ∣ a n := (dvd_pow_self p (Nat.ne_of_gt hv)).trans hjdiv
  have hpn : p ∣ n := hpa.trans h
  have hfac : 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using hpn)
  have hpow : ¬ p ^ 2 ∣ n :=
    fun hsquare ↦ hjndiv (square_divisor_divides_derivative hp hsquare)
  have hfac₂ : ¬ 2 ≤ n.factorization p :=
    fun h₂ ↦ hpow ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h₂)
  have he : n.factorization p = 1 := by omega
  have hvb : v % p ≤ 1 := by
    have hd : p ^ (v % p) ∣ n := hjdiv.trans h
    exact ((hp.pow_dvd_iff_le_factorization (by omega)).mp hd).trans he.le
  have hvpos : 0 < v % p := hv
  have hv1 : v % p = 1 := by omega
  have hmplace : m = place 0 j * v := by simpa only [Nat.sub_zero] using hmv
  have hrem : m % (place 0 j * p) = place 0 j := by
    rw [hmplace, Nat.mul_mod_mul_left, hv1, mul_one]
  have hcong : m % p = place 0 j % p := by
    rw [hmplace, Nat.mul_mod, hv1, mul_one, Nat.mod_mod]
  refine ⟨j, he, hpa, hrem, ?_, fun i hlt ↦ hi i (Nat.zero_le _) hlt⟩
  rw [← derivative_mod_simple_prime (by omega) hp hpn he]
  exact hcong

private theorem place_pos (k i : ℕ) : 0 < place k i := by
  induction i generalizing k with
  | zero => simp [place]
  | succ i ih => exact Nat.mul_pos (nth_prime k).pos (ih _)

private theorem large_digit_prime {f k m i : ℕ} (hf : m ≤ f) (hm : place k i ≤ m) :
    ∃ j : ℕ, k + i ≤ j ∧ (Nat.nth Nat.Prime j) ∣ expAux f k m := by
  induction i generalizing f k m with
  | zero =>
    have hm' : 0 < m := (place_pos k 0).trans_le hm
    obtain ⟨j, v, hj, _, hv, hd, _, _⟩ := first_digit_prime hm' hf
    exact ⟨j, by omega, (dvd_pow_self _ hv.ne').trans hd⟩
  | succ i ih =>
    have hm' : 0 < m := (place_pos k (i + 1)).trans_le hm
    have hp := nth_prime k
    have hlt : m / Nat.nth Nat.Prime k < m := Nat.div_lt_self hm' hp.one_lt
    have hplace : place (k + 1) i ≤ m / Nat.nth Nat.Prime k :=
      (Nat.le_div_iff_mul_le hp.pos).2 (by simpa only [place, mul_comm] using hm)
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨j, hj, hd⟩ := ih (f := f) (k := k + 1) (by omega) hplace
      rw [expAux, if_neg hm'.ne']
      exact ⟨j, by omega, dvd_mul_of_dvd_right hd _⟩

/-- A large derivative forces a correspondingly large prime divisor of
the input whenever the primorial exponential divides that input. -/
theorem large_input_prime {n k : ℕ} (h : a n ∣ n) (hk : place 0 k ≤ arithDeriv n) :
    ∃ j : ℕ, k ≤ j ∧ (Nat.nth Nat.Prime j) ∣ n := by
  obtain ⟨j, hj, hd⟩ := large_digit_prime (k := 0) (f := arithDeriv n) le_rfl hk
  exact ⟨j, by simpa using hj, hd.trans h⟩

private theorem place_succ_right (k i : ℕ) :
    place k (i + 1) = place k i * Nat.nth Nat.Prime (k + i) := by
  induction i generalizing k with
  | zero => simp [place]
  | succ i ih =>
    rw [place, ih (k + 1), place, mul_assoc]
    rw [show k + (i + 1) = k + 1 + i by omega]

private theorem dvd_place_iff (j k i : ℕ) :
    (Nat.nth Nat.Prime j) ∣ place k i ↔ k ≤ j ∧ j < k + i := by
  induction i generalizing k with
  | zero => simp [place, (nth_prime j).not_dvd_one]
  | succ i ih =>
    rw [place, (nth_prime j).dvd_mul, Nat.prime_dvd_prime_iff_eq (nth_prime j) (nth_prime k),
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.eq_iff, ih]
    omega

private theorem place_squarefree (k i : ℕ) : Squarefree (place k i) := by
  induction i generalizing k with
  | zero => simp [place]
  | succ i ih =>
    have hnd : ¬ (Nat.nth Nat.Prime k) ∣ place (k + 1) i := by
      rw [dvd_place_iff]
      omega
    rw [place, Nat.squarefree_mul ((nth_prime k).coprime_iff_not_dvd.mpr hnd)]
    exact ⟨(nth_prime k).squarefree, ih _⟩

private theorem pow_dvd_derivative {n p e : ℕ} (hp : p.Prime) (hd : p ^ (e + 1) ∣ n) :
    p ^ e ∣ arithDeriv n := by
  unfold arithDeriv
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hprod : q * p ^ e ∣ n := by
    by_cases h : q = p
    · subst q
      simpa only [pow_succ'] using hd
    · have hcop := ((Nat.coprime_primes hqp hp).mpr h).pow_right e
      exact hcop.mul_dvd_of_dvd_of_dvd hqd ((pow_dvd_pow p (by omega : e ≤ e + 1)).trans hd)
  exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd hqd).mpr hprod) _

private theorem four_dvd_derivative {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    4 ∣ arithDeriv n := by
  let e := n.factorization 2
  have he : 2 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp h4
  by_cases hgt : 3 ≤ e
  · exact pow_dvd_derivative Nat.prime_two ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr hgt)
  · have heq : n.factorization 2 = 2 := by change e = 2; omega
    unfold arithDeriv
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q
      have h2 : 2 ∣ n := (by decide : 2 ∣ 4).trans h4
      have hquot : 2 ∣ n / 2 := (Nat.dvd_div_iff_mul_dvd h2).mpr h4
      rw [heq]
      exact mul_dvd_mul hquot (dvd_refl 2)
    · have hcop := ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_right 2
      exact dvd_mul_of_dvd_left
        ((Nat.dvd_div_iff_mul_dvd hqd).mpr (hcop.mul_dvd_of_dvd_of_dvd hqd h4)) _

private theorem odd_derivative_of_odd_input {n j : ℕ} (hn : 0 < n) (ho : Odd n)
    (hdiv : Nat.nth Nat.Prime j ∣ n) (hj : n.factorization (Nat.nth Nat.Prime j) = 1)
    (hrest : ∀ q ∈ n.primeFactors, q ≠ Nat.nth Nat.Prime j → n.factorization q = 2) :
    Odd (arithDeriv n) := by
  let p := Nat.nth Nat.Prime j
  have hp := nth_prime j
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn.ne'⟩
  have hsum : 2 ∣ ∑ q ∈ n.primeFactors.erase p, n / q * n.factorization q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    rw [hrest q hq hne]
    exact dvd_mul_left _ _
  have hq : Odd (n / p) := by
    have he := Nat.mul_div_cancel' hdiv
    have hw : Odd (p * (n / p)) := by rwa [he]
    exact (Nat.odd_mul.mp hw).2
  unfold arithDeriv
  rw [← Finset.sum_erase_add _ _ hmem, show n.factorization p = 1 from hj, mul_one]
  rw [Nat.odd_iff, Nat.add_mod, Nat.mod_eq_zero_of_dvd hsum, Nat.odd_iff.mp hq]

/-- The first simple prime of a counterexample cannot be its largest prime. -/
private theorem larger_for_first_digit {n j : ℕ} (hn : 2 < n) (h : a n ∣ n)
    (hj : n.factorization (Nat.nth Nat.Prime j) = 1)
    (hja : Nat.nth Nat.Prime j ∣ a n)
    (hmod : arithDeriv n % (place 0 j * Nat.nth Nat.Prime j) = place 0 j)
    (hsmall : ∀ i < j, (Nat.nth Nat.Prime i) ∣ arithDeriv n) :
    ∃ k : ℕ, j < k ∧ (Nat.nth Nat.Prime k) ∣ n := by
  let p := Nat.nth Nat.Prime j
  have hp := nth_prime j
  have hpn : p ∣ n := hja.trans h
  by_contra! hcontra
  have hlt : arithDeriv n < place 0 (j + 1) := by
    by_contra! hh
    obtain ⟨k, hk, hkn⟩ := large_input_prime h hh
    exact hcontra k (by omega) hkn
  rw [place_succ_right, zero_add] at hlt
  have heq : arithDeriv n = place 0 j := (Nat.mod_eq_of_lt hlt).symm.trans hmod
  have hsf : Squarefree (arithDeriv n) := heq ▸ place_squarefree 0 j
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  by_cases hz : j = 0
  · subst j
    have hp2 : p = 2 := Nat.nth_prime_zero_eq_two
    have hb : n / p * n.factorization p ≤ arithDeriv n :=
      Finset.single_le_sum (f := fun q ↦ n / q * n.factorization q)
        (fun q _ ↦ Nat.zero_le _) hmem
    have hfac : n.factorization 2 = 1 := by simpa only [Nat.nth_prime_zero_eq_two] using hj
    have hb' : n / 2 ≤ 1 := by simpa [p, Nat.nth_prime_zero_eq_two, hfac, heq, place] using hb
    rw [hp2] at hpn
    obtain ⟨m, hm⟩ := hpn
    omega
  · have h2m : 2 ∣ arithDeriv n := by
      rw [heq, ← Nat.nth_prime_zero_eq_two, dvd_place_iff]
      omega
    have hfaceq (q) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        n.factorization q = 2 := by
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨k, hk⟩ : ∃ k, Nat.nth Nat.Prime k = q := by
        have hmemq : q ∈ Set.range (Nat.nth Nat.Prime) := by
          rwa [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
        exact hmemq
      have hklt : k < j := by
        by_contra! hkj
        have hkj' : k ≠ j := by
          intro heq
          subst k
          exact hne hk.symm
        exact hcontra k (by omega) (hk.symm ▸ hqd)
      have hqmd : q ∣ arithDeriv n := hk ▸ hsmall k hklt
      have hqge : 1 ≤ n.factorization q :=
        (hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using hqd)
      have hqne : n.factorization q ≠ 1 := by
        intro he
        have hcong := derivative_mod_simple_prime (by omega : 0 < n) hqp hqd he
        rw [Nat.mod_eq_zero_of_dvd hqmd] at hcong
        have hqdiv := Nat.dvd_of_mod_eq_zero hcong.symm
        have hsq := (Nat.dvd_div_iff_mul_dvd hqd).mp hqdiv
        have hfac := (hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp
          (show q ^ 2 ∣ n by simpa only [pow_two] using hsq)
        omega
      have hqh : ¬ 3 ≤ n.factorization q := by
        intro he
        have hqd' := pow_dvd_derivative (e := 2) hqp
          ((hqp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr he)
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf q hqp) (by simpa [pow_two] using hqd')
      omega
    by_cases hn2 : 2 ∣ n
    · have hp2 : p ≠ 2 := by
        intro h
        exact hz ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
          (h.trans Nat.nth_prime_zero_eq_two.symm))
      have he := hfaceq 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, by omega⟩) hp2.symm
      have hsq : 4 ∣ n :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (by omega : n ≠ 0)).mpr he.ge
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two)
        (four_dvd_derivative (by omega) hsq)
    · have hrem : n % 2 ≠ 0 := fun h ↦ hn2 (Nat.dvd_of_mod_eq_zero h)
      have ho : Odd n := Nat.odd_iff.mpr (by omega)
      have hodd := odd_derivative_of_odd_input (by omega) ho hpn hj hfaceq
      have hwrong := Nat.odd_iff.mp hodd
      rw [Nat.mod_eq_zero_of_dvd h2m] at hwrong
      omega

theorem first_digit_conditions {n : ℕ} (hn : 2 < n) (h : a n ∣ n) :
    ∃ j : ℕ, let p := Nat.nth Nat.Prime j
      n.factorization p = 1 ∧
      arithDeriv n % (place 0 j * p) = place 0 j ∧
      (n / p) % p = place 0 j % p ∧
      (∀ i < j, (Nat.nth Nat.Prime i) ∣ arithDeriv n) ∧
      ∃ k : ℕ, j < k ∧ (Nat.nth Nat.Prime k) ∣ n := by
  obtain ⟨j, hj, hja, hmod, hquot, hsmall⟩ := simple_prime_of_divisible (by omega) h
  exact ⟨j, hj, hmod, hquot, hsmall, larger_for_first_digit hn h hj hja hmod hsmall⟩

private theorem place_zero_eq_product (j : ℕ) :
    place 0 j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
  induction j with
  | zero => simp [place]
  | succ j ih => rw [place_succ_right, zero_add, Finset.prod_range_succ, ih]

/-- The arithmetic derivative is odd. The first prime is then 2. -/
def H1 : Prop :=
  ∀ n : ℕ, 447 < n → ¬ Squarefree n →
    n.factorization 2 = 1 → arithDeriv n % 2 = 1 →
    (∃ q : ℕ, 2 < q ∧ q.Prime ∧ q ∣ n) →
    (∀ k : ℕ, (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) ≤ arithDeriv n →
      ∃ i : ℕ, k ≤ i ∧ (Nat.nth Nat.Prime i) ∣ n) →
    ¬ a n ∣ n

/-- The first nonzero digit lies beyond the digit for 2. -/
def H2 : Prop :=
  ∀ n j : ℕ, 447 < n → ¬ Squarefree n → 0 < j →
    let p := Nat.nth Nat.Prime j
    let P := ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i
    n.factorization p = 1 →
    arithDeriv n % (P * p) = P → (n / p) % p = P % p →
    (∀ i < j, (Nat.nth Nat.Prime i) ∣ arithDeriv n) →
    (∃ k : ℕ, j < k ∧ (Nat.nth Nat.Prime k) ∣ n) →
    (∀ k : ℕ, (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) ≤ arithDeriv n →
      ∃ i : ℕ, k ≤ i ∧ (Nat.nth Nat.Prime i) ∣ n) →
    ¬ a n ∣ n

theorem main : H1 → H2 → OMA.R_oeis_a327859_R1.H2 := by
  intro h1 h2 n hn hsf h
  obtain ⟨j, hfac, hm, hquot, hsmall, hlarge⟩ := first_digit_conditions (by omega) h
  have hsize (k : ℕ) (hk : (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i) ≤ arithDeriv n) :=
    large_input_prime h (by rwa [place_zero_eq_product])
  by_cases hj : j = 0
  · subst j
    obtain ⟨k, hk, hkd⟩ := hlarge
    have hgt : 2 < Nat.nth Nat.Prime k := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hk
    exact h1 n hn hsf (by simpa only [Nat.nth_prime_zero_eq_two] using hfac)
      (by simpa [place, Nat.nth_prime_zero_eq_two] using hm) ⟨_, hgt, nth_prime k, hkd⟩ hsize h
  · exact h2 n j hn hsf (Nat.pos_of_ne_zero hj) hfac (by simpa only [place_zero_eq_product] using hm)
      (by simpa only [place_zero_eq_product] using hquot) hsmall hlarge hsize h

end OMA.R_oeis_a327859_R1_H2_R2
