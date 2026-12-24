import OMAReductions.R_oeis_a064807_R1_H3_R1

/-!
For OEIS A064807, constrain the possible prime factors of a counterexample
before splitting into four multiplier and parity classes.

* A triply perfect n coprime to 15 has at least seven distinct prime factors.
  With only six, exact abundancy at 2 and a comparison of ordered products
  force all primes below 66. The allowed orders of 2 leave exponents 4 or 9.
  The former gives too small a divisor sum. The latter forces 11, then 19,
  and then a second factor of 3 in the divisor sum.
* For even triply perfect n with residue 7 missing the factor 7, use the
  factorization of the Mersenne divisor from the power of two to exclude
  every support of size at most five.
* At higher multipliers the general initial segment bound gives explicit
  constraints on the cardinality, the largest prime, and n itself. A residue
  of 5 forces a multiple of 3 as multiplier, even when n is odd.
-/
-- Credit: @treybeathard-jpg

namespace OMA.R_oeis_a064807_R1_H3_R1_H2_R1

open ArithmeticFunction
open scoped Classical

lemma sigma_three_dvd {n : ℕ} (h : n % 3 = 2) : 3 ∣ ArithmeticFunction.sigma 1 n := by
  have pair (x y : ℕ) (hp : (x*y) % 3 = 2) : 3 ∣ x+y := by
    have table : ∀ a b : Fin 3, (a.val*b.val) % 3 = 2 → (a.val+b.val) % 3 = 0 := by
      decide
    rw [Nat.mul_mod] at hp
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    exact table ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩ hp
  have hsum : 3 ∣ ∑ d ∈ n.divisors, (d + n/d) := by
    apply Finset.dvd_sum
    intro d hd
    apply pair
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    exact h
  have hcomp := ArithmeticFunction.sigma_eq_sum_div 1 n
  simp only [pow_one] at hcomp
  rw [Finset.sum_add_distrib, ← ArithmeticFunction.sigma_one_apply, ← hcomp, ← two_mul] at hsum
  exact (Nat.prime_three.dvd_mul.mp hsum).resolve_left (by decide)

lemma factor_even {n k p : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = k*n)
    (h9k : ¬ 9 ∣ k)
    (hp : p.Prime) (hr : p % 3 = 2) : Even (n.factorization p) := by
  by_contra hodd
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hodd
  let a := p ^ n.factorization p
  let b := n / a
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime a b :=
    (Nat.coprime_ordCompl hp (show n ≠ 0 by omega)).pow_left _
  have ha : a % 3 = 2 := by
    have h2 : p ≡ 2 [MOD 3] := hr
    have hh : p^2 ≡ 1 [MOD 3] := (h2.pow 2).trans (by decide)
    have hm := (hh.pow t).mul h2
    rw [one_pow, one_mul] at hm
    unfold a
    rw [ht, pow_succ, pow_mul]
    exact hm
  have hb : b % 3 = 2 := by
    have hr' : (a*b) % 3 = 1 := by rw [hab]; omega
    rw [Nat.mul_mod, ha] at hr'
    omega
  have h9 : 9 ∣ ArithmeticFunction.sigma 1 n := by
    rw [← hab, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact Nat.mul_dvd_mul (sigma_three_dvd ha) (sigma_three_dvd hb)
  rw [hs] at h9
  have hc : Nat.Coprime 9 n := by
    change Nat.gcd 9 n = 1
    rw [Nat.gcd_rec, h]
    decide
  exact h9k (hc.dvd_of_dvd_mul_right h9)

lemma two_even {n : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = 3*n) :
    Even (n.factorization 2) := by
  exact factor_even h hs (by decide) Nat.prime_two (by decide)

lemma three_dvd {n k : ℕ} (h : n % 3 = 2) (hs : ArithmeticFunction.sigma 1 n = k*n) :
    3 ∣ k := by
  have hk := sigma_three_dvd h
  rw [hs] at hk
  exact (Nat.prime_three.dvd_mul.mp hk).resolve_right (by omega)

lemma idx_two {n k : ℕ} (hn : 1 < n) (hs : ArithmeticFunction.sigma 1 n = k*n) :
    2 ≤ k := by
  have hne : n ≠ 0 := by omega
  have sub : ({1,n} : Finset ℕ) ⊆ n.divisors :=
    Finset.insert_subset (Nat.one_mem_divisors.mpr hne)
      (Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self n hne))
  have lb : 1+n ≤ k*n := by
    rw [← hs, ArithmeticFunction.sigma_one_apply]
    simpa [hn.ne] using Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
  by_contra h
  have hle := Nat.mul_le_mul_right n (show k ≤ 1 by omega)
  omega

lemma idx_even {n k : ℕ} (hmod : n % 3 = 2) (ho : Odd n)
    (hs : ArithmeticFunction.sigma 1 n = k*n) : Even k := by
  have hz : (ArithmeticFunction.sigma 1 n : ZMod 2) = 0 := by
    rw [sigma_one_apply, Nat.cast_sum,
      ← Nat.sum_divisorsAntidiagonal (fun d _ => (d : ZMod 2))]
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_
      (fun p hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp) (fun _ _ => rfl)
    · intro p hp
      have hl := ho.of_dvd_nat (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp))
      have hr := ho.of_dvd_nat (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp))
      change (p.1 : ZMod 2) + p.2 = 0
      rw [hl.natCast_zmod_two, hr.natCast_zmod_two]
      decide
    · intro p hp _ he
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hsame : p.2 = p.1 := congrArg Prod.fst he
      rw [← hprod, hsame, Nat.mul_mod] at hmod
      rcases show p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2 by omega with h | h | h <;>
        norm_num [h] at hmod
  rw [hs, Nat.cast_mul, ho.natCast_zmod_two, mul_one] at hz
  exact ZMod.natCast_eq_zero_iff_even.mp hz

lemma compareProducts (S T : Finset ℕ) (hS : ∀ p ∈ S, 1 < p) (hT : ∀ p ∈ T, 1 < p)
    (order : ∀ p ∈ S \ T, ∀ q ∈ T \ S, q ≤ p)
    (card : S.card ≤ T.card) :
    (∏ p ∈ S, p) * (∏ p ∈ T, (p-1)) ≤ (∏ p ∈ T, p) * (∏ p ∈ S, (p-1)) := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.prod_empty, one_mul, mul_one]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at card
    -- Pair a with itself when possible, and otherwise use a spare element of T.
    have pair : ∃ q ∈ T, q ∉ S ∧ a ∉ T.erase q ∧ q ≤ a := by
      by_cases hat : a ∈ T
      · exact ⟨a,hat,ha,Finset.notMem_erase _ _,le_rfl⟩
      obtain ⟨q,hq,hqs⟩ := Finset.exists_mem_notMem_of_card_lt_card card
      have hqa : q ≠ a := by rintro rfl; contradiction
      refine ⟨q,hq,hqs,fun h => hat (Finset.mem_of_mem_erase h),?_⟩
      exact order a (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hat⟩) q
        (Finset.mem_sdiff.mpr ⟨hq,fun h => (Finset.mem_insert.mp h).elim hqa hqs⟩)
    obtain ⟨q,hq,hqs,hat,hqa⟩ := pair
    have ord : ∀ p ∈ S \ T.erase q, ∀ r ∈ T.erase q \ S, r ≤ p := by
      intro p hp r hr
      obtain ⟨hps,hpt⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hrt,hrs⟩ := Finset.mem_sdiff.mp hr
      have hpq : p ≠ q := by rintro rfl; contradiction
      have hra : r ≠ a := by rintro rfl; contradiction
      exact order p (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hps,
        fun h => hpt (Finset.mem_erase.mpr ⟨hpq,h⟩)⟩) r
        (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hrt,
          fun h => (Finset.mem_insert.mp h).elim hra hrs⟩)
    have rem := ih (T.erase q) (fun p h => hS p (Finset.mem_insert_of_mem h))
      (fun p h => hT p (Finset.mem_of_mem_erase h)) ord
      (by rw [Finset.card_erase_of_mem hq]; omega)
    have factor : a * (q-1) ≤ q * (a-1) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, mul_comm a q]
      exact Nat.sub_le_sub_left hqa _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ← Finset.mul_prod_erase T (fun p => p-1) hq, ← Finset.mul_prod_erase T (fun p => p) hq]
    convert Nat.mul_le_mul factor rem using 1 <;> ring

lemma sigma_strict {n k : ℕ} (hn : 1 < n) (hs : ArithmeticFunction.sigma 1 n = k*n) :
    k * (∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have h : ArithmeticFunction.sigma 1 n * (∏ p ∈ n.primeFactors, (p-1)) <
      (∏ p ∈ n.primeFactors, p ^ n.factorization p) * ∏ p ∈ n.primeFactors, p := by
    rw [sigma_one_apply, Nat.sum_divisors hn0, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_lt_prod_of_nonempty ?_ ?_ (Nat.nonempty_primeFactors.mpr hn)
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Nat.mul_pos (Finset.sum_pos (fun i _ => pow_pos hpr.pos i)
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))) (Nat.sub_pos_of_lt hpr.one_lt)
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      rw [geom_sum_mul_of_one_le hpr.one_lt.le, ← pow_succ]
      exact Nat.sub_lt (pow_pos hpr.pos _) Nat.one_pos
  rw [hs, ← Nat.prod_primeFactors_pow_factorization hn0, mul_comm k n, mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

lemma size_barrier {n b : ℕ} (T : Finset ℕ) (ht : ∀ p ∈ T, p < b)
    (hs : ∀ p ∈ n.primeFactors, p ∉ T → b ≤ p)
    (hcard : T.card < n.primeFactors.card) : b * (∏ p ∈ T, p) ≤ n := by
  by_cases hb : b = 0
  · simp [hb]
  have hn : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hcard
  let I := T ∩ n.primeFactors
  have hI : I ⊆ T := Finset.inter_subset_left
  have hJ : I ⊆ n.primeFactors := Finset.inter_subset_right
  have gap : (T \ I).card + 1 ≤ (n.primeFactors \ I).card := by
    rw [Finset.card_sdiff_of_subset hI, Finset.card_sdiff_of_subset hJ]
    have := Finset.card_le_card hI
    omega
  have upper : (∏ p ∈ T \ I, p) ≤ b ^ (T \ I).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => (ht p (Finset.mem_sdiff.mp hp).1).le)
  have lower : b ^ (n.primeFactors \ I).card ≤ ∏ p ∈ n.primeFactors \ I, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨h,hh⟩ := Finset.mem_sdiff.mp hp
    exact hs p h fun hpT => hh (Finset.mem_inter.mpr ⟨hpT,h⟩)
  refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  rw [← Finset.prod_sdiff hI, ← Finset.prod_sdiff hJ, ← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ b * b ^ (T \ I).card := Nat.mul_le_mul_left b upper
    _ = b ^ ((T \ I).card + 1) := (pow_succ' _ _).symm
    _ ≤ b ^ (n.primeFactors \ I).card := Nat.pow_le_pow_right (by omega) gap
    _ ≤ _ := lower

lemma support {n k : ℕ} (hn : 1 < n) (hs : ArithmeticFunction.sigma 1 n = k*n)
    (b : ℕ) (T : Finset ℕ) (ht : ∀ p ∈ T, 1 < p ∧ p < b)
    (hcut : ∀ p ∈ n.primeFactors, p ∉ T → b ≤ p)
    (limit : (∏ p ∈ T, p) ≤ k * (∏ p ∈ T, (p-1))) :
    T.card < n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, b ≤ p) ∧
      b * (∏ p ∈ T, p) ≤ n := by
  have card : T.card < n.primeFactors.card := by
    by_contra! h
    have hp := compareProducts n.primeFactors T
      (fun _ hx => (Nat.prime_of_mem_primeFactors hx).one_lt) (fun p hx => (ht p hx).1)
      (fun p hx q hy => (ht q (Finset.mem_sdiff.mp hy).1).2.le.trans
        (hcut p (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)) h
    have htpos : 0 < ∏ p ∈ T, (p-1) :=
      Finset.prod_pos (fun p hx => Nat.sub_pos_of_lt (ht p hx).1)
    apply (Nat.mul_lt_mul_of_pos_right (sigma_strict hn hs) htpos).not_ge
    refine hp.trans ?_
    rw [mul_assoc, mul_comm (∏ p ∈ n.primeFactors, (p-1)), ← mul_assoc]
    exact Nat.mul_le_mul_right _ limit
  obtain ⟨p,hp,hpt⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  exact ⟨card, ⟨p,hp,hcut p hp hpt⟩, size_barrier T (fun q hq => (ht q hq).2) hcut card⟩

lemma sieve {n k : ℕ} (hn : 1 < n) (hs : ArithmeticFunction.sigma 1 n = k*n)
    (d : ℕ) (o : Bool) (ho : o = true → Odd n) (h3 : ¬3 ∣ n) (hd : ¬d ∣ n) :
    ∀ b : ℕ, let T := (Finset.range b).filter (fun p => Nat.Prime p ∧ p ≠ 3 ∧ p ≠ d ∧ (o = true → p ≠ 2));
      (∏ p ∈ T, p) ≤ k * (∏ p ∈ T, (p-1)) →
        T.card < n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, b ≤ p) ∧
        b * (∏ p ∈ T, p) ≤ n := by
  intro b T lim
  apply support hn hs b T _ _ lim
  · intro p hp
    obtain ⟨hlt,hp',_⟩ := Finset.mem_filter.mp hp
    exact ⟨hp'.one_lt, Finset.mem_range.mp hlt⟩
  · intro p hp hout
    by_contra! h
    apply hout
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, Nat.prime_of_mem_primeFactors hp,
      fun e => h3 (e ▸ hdiv), fun e => hd (e ▸ hdiv), ?_⟩
    intro ht e
    have := (ho ht).of_dvd_nat hdiv
    subst p
    exact (by decide : ¬ Odd 2) this

lemma mdiv {n : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h7 : ¬ 7 ∣ n) :
    let M := 2^(n.factorization 2+1)-1
    (¬ 7 ∣ M) ∧ M.primeFactors ⊆ n.primeFactors := by
  intro M
  have hn : n ≠ 0 := by omega
  have hM : M % 3 = 1 := by
    obtain ⟨t, ht⟩ := two_even h hs
    have he : 2^2 ≡ 1 [MOD 3] := by decide
    have hp := he.pow t
    rw [one_pow] at hp
    have hm : 2^(n.factorization 2+1) % 3 = 2 := by
      rw [ht, ← two_mul, pow_succ, pow_mul]
      exact hp.mul_right 2
    have shift (d : ℕ) (hd : d % 3 = 2) : (d-1) % 3 = 1 := by omega
    exact shift _ hm
  have hsig : ArithmeticFunction.sigma 1 (2^n.factorization 2) = M := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [show (2:ℕ)-1 = 1 by decide, mul_one] using
      geom_sum_mul_of_one_le (show (1:ℕ) ≤ 2 by decide) (n.factorization 2 + 1)
  have hd : M ∣ 3*n := by
    rw [← hs]
    have hc := (Nat.coprime_ordCompl Nat.prime_two hn).pow_left (n.factorization 2)
    have prod := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    rw [Nat.ordProj_mul_ordCompl_eq_self, hsig] at prod
    rw [prod]
    exact dvd_mul_right M _
  have hcop : Nat.Coprime M 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hdiv := hcop.dvd_of_dvd_mul_left hd
  exact ⟨fun h7M => h7 (h7M.trans hdiv), Nat.primeFactors_mono hdiv hn⟩

lemma mersenne_shape {a : ℕ} (ha : 0 < a) (he : Even a) (h7 : ¬ 7 ∣ 2^(a+1)-1) :
    let M := 2^(a+1)-1
    (∀ p ∈ M.primeFactors, 23 ≤ p) ∧ (M.Prime ∨ 2 ≤ M.primeFactors.card) := by
  intro M
  have h4 : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 2 ≤ a+1)
  have hmin : 4 ≤ 2^(a+1) := Nat.le_of_dvd (by positivity) h4
  have hM : M + 1 = 2^(a+1) := Nat.sub_add_cancel (by omega)
  have hsmall (p : ℕ) (hp : p ∈ M.primeFactors) : 23 ≤ p := by
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := by rintro rfl; omega
    have hne : p ≠ 7 := fun h => h7 (h ▸ hd)
    by_contra! hlt
    have table : ∀ p : Fin 23, p.val.Prime → p.val ≠ 2 → p.val ≠ 7 →
        ∃ b : Fin 10, p.val ∣ 2^b.val+1 := by decide
    obtain ⟨b, hb⟩ := table ⟨p,hlt⟩ hpr h2 hne
    have odd : Odd (a+1) := he.add_one
    have hm : 1 ≡ 2^(a+1) [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
    have ht := (hm.pow b.val).add_right 1
    rw [one_pow, ← pow_mul, mul_comm (a+1), pow_mul] at ht
    have hv : p ∣ (2^b.val)^(a+1)+1 := by
      apply dvd_trans hb
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^b.val) 1
    have hu : p ∣ 2 := (ht.dvd_iff dvd_rfl).mpr hv
    exact h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hu)
  refine ⟨hsmall, ?_⟩
  by_cases hi : IsPrimePow M
  · left
    obtain ⟨p, j, hp, hj, hpow⟩ := (isPrimePow_nat_iff _).mp hi
    have hpM : p ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, by rw [← hpow]; exact dvd_pow_self _ hj.ne', by omega⟩
    have hpl := hsmall p hpM
    obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
    rcases Nat.even_or_odd j with h | ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := h
      have hh : 1 ≡ p^2 [MOD 4] := by
        have : p^2 = 4*(s*s+s)+1 := by rw [hs]; ring
        change 1 % 4 = p^2 % 4
        omega
      have hc := hh.pow i
      rw [one_pow, ← pow_mul, two_mul, ← hi, hpow] at hc
      change 1 % 4 = M % 4 at hc
      omega
    · have lift (k : ℕ) : ∃ u : ℕ, Odd u ∧ p^(2*k+1)+1 = (p+1)*u := by
        induction k with
        | zero => exact ⟨1, by decide, by simp⟩
        | succ k ih =>
          obtain ⟨u, ⟨v, hv⟩, hu⟩ := ih
          refine ⟨u + 2*s*p^(2*k+1), ⟨v+s*p^(2*k+1), by rw [hv]; ring⟩, ?_⟩
          rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, mul_add (p+1) u, ← hu, hs]
          ring
      obtain ⟨u, hu, hprod⟩ := lift i
      rw [hpow, hM] at hprod
      have hd : u ∣ 2^(a+1) := hprod ▸ dvd_mul_left _ _
      obtain ⟨k, _, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have hk : k = 0 := by
        by_contra h
        have h2 : 2 ∣ u := by rw [heq]; exact dvd_pow_self _ h
        obtain ⟨v, hv⟩ := hu
        omega
      rw [hk, pow_zero] at heq
      rw [heq, mul_one] at hprod
      rwa [show M = p by omega]
  · right
    exact Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ M)).mp hi)

lemma weighted {n a p : ℕ} (hn : 1 < n) (h2 : 2 ∣ n) (ha : a = n.factorization 2)
    (hp : p = 2^(a+1)-1) (hp' : p ∈ n.primeFactors) (hbig : 23 ≤ p)
    (hs : ArithmeticFunction.sigma 1 n = 3*n) :
    let S := (n.primeFactors.erase 2).erase p
    3*(p+1)*(p-1)*(∏ q ∈ S, (q-1)) ≤ 2*p*p*(∏ q ∈ S, q) := by
  have hn0 : n ≠ 0 := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
  let O := n.primeFactors.erase 2
  have hpo : p ∈ O := Finset.mem_erase.mpr ⟨by omega,hp'⟩
  have hsum : (∑ i ∈ Finset.range (n.factorization 2 + 1), (2 : ℕ)^i) = p := by
    rw [hp,ha]
    simpa only [show (2 : ℕ) - 1 = 1 by rfl,mul_one] using
      geom_sum_mul_of_one_le (show 1 ≤ (2 : ℕ) by decide) (n.factorization 2 + 1)
  let M := ∏ q ∈ O, q ^ n.factorization q
  have hm : 0 < M := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos _
  have hnM : n = 2^a * M := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [← Finset.mul_prod_erase _ _ hmem,← ha] at h
    exact h
  have bound : ArithmeticFunction.sigma 1 n * (∏ q ∈ O, (q-1)) ≤
      p * (M * ∏ q ∈ O, q) := by
    rw [sigma_one_apply,Nat.sum_divisors hn0,← Finset.mul_prod_erase _ _ hmem,hsum,mul_assoc]
    apply Nat.mul_le_mul_left
    unfold M O
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    rw [geom_sum_mul_of_one_le hpr.one_lt.le, ← pow_succ]
    exact Nat.sub_le _ _
  have cancel : 3 * 2^a * (∏ q ∈ O, (q-1)) ≤ p * ∏ q ∈ O, q := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [hs] at bound
    nth_rw 1 [hnM] at bound
    convert bound using 1 <;> ring
  have hp1 : p+1 = 2^a * 2 := by
    rw [hp,pow_succ]
    exact Nat.sub_add_cancel (show 0 < (2 : ℕ)^a * 2 by positivity)
  rw [← Finset.mul_prod_erase O (fun q => q-1) hpo,
    ← Finset.mul_prod_erase O (fun q => q) hpo] at cancel
  change 3*(p+1)*(p-1)*(∏ q ∈ O.erase p, (q-1)) ≤ 2*p*p*(∏ q ∈ O.erase p, q)
  rw [hp1]
  convert Nat.mul_le_mul_left 2 cancel using 1 <;> ring

lemma single {n p : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h7 : ¬7 ∣ n) (h2 : 2 ∣ n) (hp : p = 2^(n.factorization 2+1)-1)
    (hp' : p ∈ n.primeFactors) (hbig : 23 ≤ p) : 6 ≤ n.primeFactors.card := by
  by_contra! small
  have hn : 1 < n := by omega
  have h3 : ¬ 3 ∣ n := by omega
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,by omega⟩
  have hpe : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by omega,hp'⟩
  let S := (n.primeFactors.erase 2).erase p
  let T := (Finset.range 14).filter fun q => Nat.Prime q ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7
  have tcard : T.card = 3 := by decide
  have tprod : (∏ q ∈ T, q) = 715 := by decide
  have tpred : (∏ q ∈ T, (q-1)) = 480 := by decide
  have card : S.card ≤ T.card := by
    unfold S
    rw [Finset.card_erase_of_mem hpe, Finset.card_erase_of_mem ht, tcard]
    omega
  have pos (q : ℕ) (hq : q ∈ S) : 1 < q :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).one_lt
  have ord : ∀ q ∈ S \ T, ∀ r ∈ T \ S, r ≤ q := by
    intro q hq r hr
    obtain ⟨hqS,hqT⟩ := Finset.mem_sdiff.mp hq
    have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hqS)
    have hd := Nat.dvd_of_mem_primeFactors hq'
    by_contra! hqr
    exact hqT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqr.trans hrlt),
      Nat.prime_of_mem_primeFactors hq',hne,fun e => h3 (e ▸ hd),fun e => h7 (e ▸ hd)⟩)
  have bound := compareProducts S T pos
    (fun q hq => (Finset.mem_filter.mp hq).2.1.one_lt) ord card
  rw [tprod,tpred] at bound
  have hw := weighted hn h2 rfl hp hp' hbig hs
  change 3*(p+1)*(p-1)*(∏ q ∈ S, (q-1)) ≤ 2*p*p*(∏ q ∈ S, q) at hw
  have strong : 2*p*p*715 < 3*(p+1)*(p-1)*480 := by
    zify [show 1 ≤ p by omega]
    nlinarith
  have hp0 : 0 < ∏ q ∈ S, (q-1) :=
    Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (pos q hq)
  linarith only [Nat.mul_le_mul_right 480 hw, Nat.mul_le_mul_left (2*p*p) bound,
    Nat.mul_lt_mul_of_pos_right strong hp0]

lemma twoLarge {n p q : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h7 : ¬7 ∣ n) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hlo : 23 ≤ p) (hlt : p < q) : 6 ≤ n.primeFactors.card := by
  by_contra! hcnt
  let S := (n.primeFactors.erase p).erase q
  have hq' := Finset.mem_erase.mpr ⟨hlt.ne', hq⟩
  let T : Finset ℕ := {2,5,11}
  have low : ∀ z : Fin 12, z.val.Prime → z.val ≠ 3 → z.val ≠ 7 → z.val ∈ T := by decide
  have prin (z : ℕ) (hz : z ∈ S) : z ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hbound : (∏ z ∈ S, z)*40 ≤ 110*(∏ z ∈ S, (z-1)) := by
    have ht : (∏ z ∈ T, (z-1)) = 40 := by decide
    have hu : (∏ z ∈ T, z) = 110 := by decide
    rw [← ht, ← hu]
    apply compareProducts
    · exact fun z hz => (Nat.prime_of_mem_primeFactors (prin z hz)).one_lt
    · simp [T]
    · intro u hu v hv
      have hv' : v ≤ 11 := by
        have hvT := (Finset.mem_sdiff.mp hv).1
        simp [T] at hvT
        omega
      by_contra! hvu
      obtain ⟨huS,huT⟩ := Finset.mem_sdiff.mp hu
      have hd := Nat.dvd_of_mem_primeFactors (prin u huS)
      exact huT (low ⟨u,by omega⟩ (Nat.prime_of_mem_primeFactors (prin u huS))
        (show u ≠ 3 by intro e; subst u; omega) (show u ≠ 7 by intro e; subst u; contradiction))
    · have ht : T.card = 3 := by decide
      unfold S
      rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp, ht]
      omega
  have strict := sigma_strict (show 1 < n by omega) hs
  rw [← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp,
    ← Finset.mul_prod_erase _ _ hq', ← Finset.mul_prod_erase _ _ hq'] at strict
  have big : 110 * (p*q) ≤ 40 * (3 * ((p-1)*(q-1))) := by
    have hq24 : 24 ≤ q := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hlo
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq24
    rw [show 23+i-1 = 22+i by omega, show 24+j-1 = 23+j by omega]
    nlinarith
  apply strict.not_ge
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 40 by decide)
  calc
    _ = p*q*((∏ z ∈ S, z)*40) := by unfold S; ring
    _ ≤ p*q*(110*(∏ z ∈ S, (z-1))) := Nat.mul_le_mul_left _ hbound
    _ = (110*(p*q))*(∏ z ∈ S, (z-1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (∏ z ∈ S, (z-1)) big).trans_eq (by unfold S; ring)

theorem evenSevenTriply {n : ℕ} (h : n % 9 = 7) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h7 : ¬7 ∣ n) (h2 : 2 ∣ n) : 6 ≤ n.primeFactors.card := by
  let M := 2^(n.factorization 2+1)-1
  have ha := Nat.prime_two.factorization_pos_of_dvd (show n ≠ 0 by omega) h2
  obtain ⟨h7M,hsub⟩ := mdiv h hs h7
  obtain ⟨large,hm⟩ := mersenne_shape ha (two_even h hs) h7M
  rcases hm with hprime | hcard
  · have hm : M ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime,dvd_refl M,hprime.ne_zero⟩
    exact single h hs h7 h2 rfl (hsub hm) (large M hm)
  · obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp hcard
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact twoLarge h hs h7 (hsub hp) (hsub hq) (large p hp) hlt
    · exact twoLarge h hs h7 (hsub hq) (hsub hp) (large q hq) hlt

lemma prefixBound {n k : ℕ} (hn : 1 < n) (hs : ArithmeticFunction.sigma 1 n = k*n)
    (d : ℕ) (o : Bool) (ho : o = true → Odd n) (h3 : ¬3 ∣ n) (hd : ¬d ∣ n)
    (K b r N : ℕ) (hK : K ≤ k)
    (hc : let T := (Finset.range b).filter (fun p => Nat.Prime p ∧ p ≠ 3 ∧ p ≠ d ∧ (o = true → p ≠ 2));
      T.card + 1 = r ∧ (∏ p ∈ T, p) ≤ K * (∏ p ∈ T, (p-1)) ∧ N ≤ b * (∏ p ∈ T, p)) :
    r ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, b ≤ p) ∧ N ≤ n := by
  obtain ⟨hcard, hprod, hsize⟩ := hc
  obtain ⟨h1,h2,h3'⟩ := sieve hn hs d o ho h3 hd b (hprod.trans (Nat.mul_le_mul_right _ hK))
  exact ⟨hcard ▸ h1, h2, hsize.trans h3'⟩

lemma narrow {n : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h5 : ¬5 ∣ n) (h2 : 2 ∣ n) (hcard : n.primeFactors.card ≤ 6) :
    4 ≤ n.factorization 2 ∧ ∀ p ∈ n.primeFactors, p < 66 := by
  have hn : 1 < n := by omega
  have hn0 : n ≠ 0 := by omega
  have h3 : ¬ 3 ∣ n := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
  have trial (b : ℕ) (o : Bool) (p : ℕ) (hp : p ∈ n.primeFactors) (ho : o = true → p = 2) :
      let S := n.primeFactors.erase p
      let T := (Finset.range b).filter fun q =>
        Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (o = true → q ≠ 2)
      T.card = 5 → (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤
        (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) := by
    intro S T ct
    refine compareProducts S T
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt)
      (fun q hq => (Finset.mem_filter.mp hq).2.1.one_lt) ?_ ?_
    · intro q hq r hr
      obtain ⟨hqS,hqT⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hqS
      have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
      have hd := Nat.dvd_of_mem_primeFactors hq'
      by_contra! hqr
      exact hqT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqr.trans hrlt),
        Nat.prime_of_mem_primeFactors hq',fun e => h3 (e ▸ hd),fun e => h5 (e ▸ hd),
        fun e => (ho e) ▸ hne⟩)
    · unfold S
      rw [Finset.card_erase_of_mem hp,ct]
      omega
  have positive (p : ℕ) : 0 < ∏ q ∈ n.primeFactors.erase p, (q-1) :=
    Finset.prod_pos fun _ hq => Nat.sub_pos_of_lt
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_lt
  constructor
  · by_contra! low
    let O := n.primeFactors.erase 2
    let T := (Finset.range 20).filter fun q : ℕ =>
      Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (true = true → q ≠ 2)
    have lim : (∏ q ∈ O, q) * (∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q) * (∏ q ∈ O, (q-1)) :=
      trial 20 true 2 hmem (fun _ => rfl) (by decide)
    rw [show (∏ q ∈ T, (q-1)) = 207360 by decide,
      show (∏ q ∈ T, q) = 323323 by decide] at lim
    let a := n.factorization 2
    let d := ∑ i ∈ Finset.range (a+1), (2 : ℕ)^i
    have small : 8 * d ≤ 15 * 2^a := by
      unfold d
      change a < 4 at low
      interval_cases a <;> decide
    let M := ∏ q ∈ O, q ^ n.factorization q
    have hm : 0 < M := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos _
    have hnM : n = 2^a * M := by
      have he := Nat.prod_primeFactors_pow_factorization hn0
      rw [← Finset.mul_prod_erase _ _ hmem] at he
      exact he
    have bound : ArithmeticFunction.sigma 1 n * (∏ q ∈ O, (q-1)) ≤ d * (M * ∏ q ∈ O, q) := by
      rw [sigma_one_apply,Nat.sum_divisors hn0,← Finset.mul_prod_erase _ _ hmem,mul_assoc]
      apply Nat.mul_le_mul_left
      unfold M O
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      rw [geom_sum_mul_of_one_le hpr.one_lt.le, ← pow_succ]
      exact Nat.sub_le _ _
    have cut : 24 * (∏ q ∈ O, (q-1)) ≤ 15 * ∏ q ∈ O, q := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^a * M by positivity)
      rw [hs] at bound
      nth_rw 1 [hnM] at bound
      linarith only [Nat.mul_le_mul_left 8 bound, Nat.mul_le_mul_right (M * ∏ q ∈ O, q) small]
    have pos : 0 < ∏ q ∈ O, (q-1) := positive 2
    omega
  · intro p hp
    by_contra! large
    let S := n.primeFactors.erase p
    let T := (Finset.range 18).filter fun q : ℕ =>
      Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (false = true → q ≠ 2)
    have lim : (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) :=
      trial 18 false p hp (by simp) (by decide)
    rw [show (∏ q ∈ T, (q-1)) = 11520 by decide,
      show (∏ q ∈ T, q) = 34034 by decide] at lim
    have strict := sigma_strict hn hs
    rw [← Finset.mul_prod_erase _ (fun q => q-1) hp,
      ← Finset.mul_prod_erase _ (fun q => q) hp] at strict
    change 3 * ((p-1) * (∏ q ∈ S, (q-1))) < p * ∏ q ∈ S, q at strict
    have strong : p * 34034 < 3 * (p-1) * 11520 := by omega
    have pos : 0 < ∏ q ∈ S, (q-1) := positive p
    linarith only [Nat.mul_lt_mul_of_pos_right strict (show 0 < 11520 by decide),
      Nat.mul_le_mul_left p lim,Nat.mul_lt_mul_of_pos_right strong pos]

lemma small9 {n : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h5 : ¬5 ∣ n) (h2 : 2 ∣ n) (hcard : n.primeFactors.card ≤ 6)
    (ha : n.factorization 2 = 4 ∨ n.factorization 2 = 9) :
    n.factorization 2 = 9 ∧ 11 ∣ n ∧ ∀ p ∈ n.primeFactors, p < 24 ∨ p = 31 := by
  have hn : 1 < n := by omega
  have hn0 : n ≠ 0 := by omega
  have h3 : ¬3 ∣ n := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
  have hM : 2^(n.factorization 2+1)-1 ∣ 3*n := by
    rw [← hs,sigma_one_apply,Nat.sum_divisors hn0]
    have he : (∑ i ∈ Finset.range (n.factorization 2 + 1), (2 : ℕ)^i) =
        2^(n.factorization 2+1)-1 := by
      simpa only [show (2 : ℕ) - 1 = 1 by rfl,mul_one] using
        geom_sum_mul_of_one_le (show 1 ≤ (2 : ℕ) by decide) (n.factorization 2 + 1)
    rw [← he]
    exact Finset.dvd_prod_of_mem _ hmem
  have h31 : 31 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by decide,?_,hn0⟩
    rcases ha with ha | ha <;> rw [ha] at hM <;> norm_num at hM <;> omega
  have trial (b : ℕ) (o : Bool) (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ 31)
      (ho : o = true → p = 2) :
      let S := (n.primeFactors.erase p).erase 31
      let T := (Finset.range b).filter fun q =>
        Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (o = true → q ≠ 2)
      T.card = 4 → (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤
        (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) := by
    intro S T ct
    refine compareProducts S T
      (fun _ hq => (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).one_lt)
      (fun _ hq => (Finset.mem_filter.mp hq).2.1.one_lt) ?_ ?_
    · intro q hq r hr
      obtain ⟨hqS,hqT⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hnep,hq'⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hqS)
      have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
      have hd := Nat.dvd_of_mem_primeFactors hq'
      by_contra! hqr
      exact hqT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hqr.trans hrlt),
        Nat.prime_of_mem_primeFactors hq',fun e => h3 (e ▸ hd),fun e => h5 (e ▸ hd),
        fun e => (ho e) ▸ hnep⟩)
    · have hm : 31 ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hne.symm,h31⟩
      unfold S
      rw [Finset.card_erase_of_mem hm,Finset.card_erase_of_mem hp,ct]
      omega
  have positive (p : ℕ) : 0 < ∏ q ∈ (n.primeFactors.erase p).erase 31, (q-1) :=
    Finset.prod_pos fun _ hq => Nat.sub_pos_of_lt
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).one_lt
  have nine : n.factorization 2 = 9 := by
    rcases ha with four | nine
    · let S := (n.primeFactors.erase 2).erase 31
      let T := (Finset.range 18).filter fun q : ℕ =>
        Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (true = true → q ≠ 2)
      have lim : (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) :=
        trial 18 true 2 hmem (by decide) (fun _ => rfl) (by decide)
      rw [show (∏ q ∈ T, (q-1)) = 11520 by decide,
        show (∏ q ∈ T, q) = 17017 by decide] at lim
      have hw := weighted hn h2 four.symm (p := 31) (by decide) h31 (by decide) hs
      change 3*32*30*(∏ q ∈ S, (q-1)) ≤ 2*31*31*(∏ q ∈ S, q) at hw
      have pos : 0 < ∏ q ∈ S, (q-1) := positive 2
      omega
    · exact nine
  refine ⟨nine,?_,?_⟩
  · rw [nine] at hM
    norm_num at hM
    omega
  · intro p hp
    by_contra! bad
    obtain ⟨large,ne⟩ := bad
    let S := (n.primeFactors.erase p).erase 31
    let T := (Finset.range 14).filter fun q : ℕ =>
      Nat.Prime q ∧ q ≠ 3 ∧ q ≠ 5 ∧ (false = true → q ≠ 2)
    have lim : (∏ q ∈ S, q) * (∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q) * (∏ q ∈ S, (q-1)) :=
      trial 14 false p hp ne (by simp) (by decide)
    rw [show (∏ q ∈ T, (q-1)) = 720 by decide,
      show (∏ q ∈ T, q) = 2002 by decide] at lim
    have hm : 31 ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨ne.symm,h31⟩
    have strict := sigma_strict hn hs
    rw [← Finset.mul_prod_erase _ (fun q => q-1) hp,
      ← Finset.mul_prod_erase _ (fun q => q) hp,
      ← Finset.mul_prod_erase _ (fun q => q-1) hm,
      ← Finset.mul_prod_erase _ (fun q => q) hm] at strict
    change 3 * ((p-1) * (30 * ∏ q ∈ S, (q-1))) < p * (31 * ∏ q ∈ S, q) at strict
    have strong : p * 31 * 2002 < 3 * (p-1) * 30 * 720 := by omega
    have pos : 0 < ∏ q ∈ S, (q-1) := positive p
    linarith only [Nat.mul_lt_mul_of_pos_right strict (show 0 < 720 by decide),
      Nat.mul_le_mul_left (p*31) lim,Nat.mul_lt_mul_of_pos_right strong pos]

lemma order_test {x p t m : ℕ} (ht : 0 < t) (hpow : x^t ≡ 1 [MOD p])
    (hmin : ∀ j : Fin t, x^j.val ≡ 1 [MOD p] → j.val = 0)
    (hm : x^m ≡ 1 [MOD p]) : t ∣ m := by
  have he : x^m ≡ x^(m%t) [MOD p] := by
    calc
      x^m = x^(m%t) * (x^t)^(m/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ x^(m%t) * 1^(m/t) [MOD p] := (hpow.pow _).mul_left _
      _ = x^(m%t) := by simp
  exact Nat.dvd_of_mod_eq_zero (hmin ⟨m%t, Nat.mod_lt _ ht⟩ (he.symm.trans hm))

lemma odd_test {x p m b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ho : Odd m)
    (hm : x^m ≡ 1 [MOD p]) (hb : p ∣ x^b+1) : False := by
  have ht := (hm.pow b).add_right 1
  rw [one_pow, ← pow_mul, mul_comm m, pow_mul] at ht
  have hv : p ∣ (x^b)^m+1 := by
    apply dvd_trans hb
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (x^b) 1
  have hu : p ∣ 2 := (ht.dvd_iff dvd_rfl).mp hv
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hu)

lemma restrict2 {n : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h5 : ¬5 ∣ n) (ha : 4 ≤ n.factorization 2)
    (hsmall : ∀ p ∈ n.primeFactors, p < 66) :
    (n.factorization 2 = 4 ∨ n.factorization 2 = 9) := by
  let m := n.factorization 2 + 1
  have hm : 5 ≤ m := by unfold m; omega
  have hn : n ≠ 0 := by omega
  have hsig : ArithmeticFunction.sigma 1 (2^n.factorization 2) = 2^m-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [show (2:ℕ)-1 = 1 by decide, mul_one] using
      geom_sum_mul_of_one_le (show (1:ℕ) ≤ 2 by decide) m
  have hdiv : 2^m-1 ∣ 3*n := by
    rw [← hs]
    have hc := (Nat.coprime_ordCompl Nat.prime_two hn).pow_left (n.factorization 2)
    have prod := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    rw [Nat.ordProj_mul_ordCompl_eq_self, hsig] at prod
    rw [prod]
    exact dvd_mul_right _ _
  have small (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^m-1) : p < 66 := by
    rcases hp.dvd_mul.mp (hd.trans hdiv) with h3 | hpn
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · exact hsmall p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩)
  have block (t q : ℕ) (hq : 1 < q) (hd : q ∣ 2^t-1)
      (ht : ∀ p : Fin 66, p.val.Prime → ¬ p.val ∣ q) : ¬ t ∣ m := by
    intro htm
    obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd hq.ne'
    have hlt := small p hp (hpq.trans (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 htm)))
    exact ht ⟨p,hlt⟩ hp hpq
  have h9 := block 9 73 (by decide) (by decide) (by decide)
  have h11 := block 11 89 (by decide) (by decide) (by decide)
  have h15 := block 15 151 (by decide) (by decide) (by decide)
  have h23 := block 23 178481 (by decide) (by decide) (by decide)
  have h25 := block 25 601 (by decide) (by decide) (by decide)
  have h4 : ¬ 4 ∣ m := by
    intro he
    have : 5 ∣ 3*n := (show 5 ∣ 2^4-1 by decide).trans
      ((Nat.pow_sub_one_dvd_pow_sub_one 2 he).trans hdiv)
    omega
  have h6 : ¬ 6 ∣ m := by
    intro he
    have : 9 ∣ 3*n := (show 9 ∣ 2^6-1 by decide).trans
      ((Nat.pow_sub_one_dvd_pow_sub_one 2 he).trans hdiv)
    omega
  have oddfac (d : ℕ) (hd : 1 < d) (ho : Odd d) (hdm : d ∣ m) : 3 ∣ d ∨ 5 ∣ d := by
    have hbound : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d by omega)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show 2^d-1 ≠ 1 by omega)
    have hlt := small p hp (hpd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdm))
    have hp2 : p ≠ 2 := by
      intro e
      have : 2 ∣ 2^d := dvd_pow_self _ (by omega)
      subst p
      omega
    have heq : 2^d ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hpd).symm
    have table : ∀ u : Fin 66, u.val.Prime → u.val ≠ 2 →
        u.val = 7 ∨ u.val = 23 ∨ u.val = 31 ∨ u.val = 47 ∨
        ∃ b : Fin 31, u.val ∣ 2^b.val + 1 := by decide
    have possible : p = 7 ∨ p = 23 ∨ p = 31 ∨ p = 47 ∨
        ∃ b : Fin 31, p ∣ 2^b.val + 1 := table ⟨p,hlt⟩ hp hp2
    rcases possible with rfl | rfl | rfl | rfl | ⟨b,hb⟩
    · exact Or.inl (order_test (t := 3) (by decide) (by decide) (by decide) heq)
    · exact (h11 ((order_test (t := 11) (by decide) (by decide) (by decide) heq).trans hdm)).elim
    · exact Or.inr (order_test (t := 5) (by decide) (by decide) (by decide) heq)
    · exact (h23 ((order_test (t := 23) (by decide) (by decide) (by decide) heq).trans hdm)).elim
    · exact (odd_test hp hp2 ho heq hb).elim
  have fac (d : ℕ) (hd : 2 < d) (hdm : d ∣ m) : 3 ∣ d ∨ 5 ∣ d := by
    rcases Nat.even_or_odd d with ⟨u, rfl⟩ | ho
    · have hu : Odd u := by
        have : ¬ 4 ∣ u+u := fun he => h4 (he.trans hdm)
        exact Nat.odd_iff.mpr (by omega)
      have hu' : u ∣ u+u := dvd_add dvd_rfl dvd_rfl
      exact (oddfac u (by omega) hu (hu'.trans hdm)).imp
        (fun h => h.trans hu') (fun h => h.trans hu')
    · exact oddfac d (by omega) ho hdm
  rcases fac m (by omega) dvd_rfl with h3 | h5m
  · have hd : m / 3 ∣ m := Nat.div_dvd_of_dvd h3
    have hq : 2 < m/3 := by omega
    have := fac _ hq hd
    omega
  · have hd : m / 5 ∣ m := Nat.div_dvd_of_dvd h5m
    have hq : m/5 ≤ 2 := by
      by_contra! hgt
      have := fac _ hgt hd
      omega
    unfold m at h5m hq
    omega

lemma testorders {p q m : ℕ} (hp : p = 11 ∨ p = 19)
    (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h5 : q ≠ 5)
    (hsmall : q < 24 ∨ q = 31) (hne : q ≠ p) (ho : Odd m)
    (hm : p^m ≡ 1 [MOD q]) : 3 ∣ m := by
  have hq32 : q < 32 := by omega
  rcases hp with rfl | rfl
  · have table : ∀ u : Fin 32, u.val.Prime → u.val ≠ 2 → u.val ≠ 3 → u.val ≠ 5 →
        (u.val < 24 ∨ u.val = 31) → u.val ≠ 11 →
        u.val = 7 ∨ u.val = 19 ∨ ∃ b : Fin 16, u.val ∣ 11^b.val+1 := by decide
    have cases : q = 7 ∨ q = 19 ∨ ∃ b : Fin 16, q ∣ 11^b.val+1 :=
      table ⟨q,hq32⟩ hq h2 h3 h5 hsmall hne
    rcases cases with rfl | rfl | ⟨b,hb⟩
    · exact order_test (t := 3) (by decide) (by decide) (by decide) hm
    · exact order_test (t := 3) (by decide) (by decide) (by decide) hm
    · exact (odd_test hq h2 ho hm hb).elim
  · have table : ∀ u : Fin 32, u.val.Prime → u.val ≠ 2 → u.val ≠ 3 → u.val ≠ 5 →
        (u.val < 24 ∨ u.val = 31) → u.val ≠ 19 →
        u.val = 31 ∨ ∃ b : Fin 12, u.val ∣ 19^b.val+1 := by decide
    have cases : q = 31 ∨ ∃ b : Fin 12, q ∣ 19^b.val+1 :=
      table ⟨q,hq32⟩ hq h2 h3 h5 hsmall hne
    rcases cases with rfl | ⟨b,hb⟩
    · exact dvd_trans (show 3 ∣ 15 by decide)
        (order_test (t := 15) (by decide) (by decide) (by decide) hm)
    · exact (odd_test hq h2 ho hm hb).elim

lemma oddBlock {n p : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (ha : n.factorization 2 = 9) (hp : p.Prime) (hne : p ≠ 2) :
    (∑ i ∈ Finset.range (n.factorization p+1), p^i) ∣ n := by
  let m := n / 2^n.factorization 2
  have hn : n ≠ 0 := by omega
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  have hmdiv : ArithmeticFunction.sigma 1 m ∣ n := by
    have hc := (Nat.coprime_ordCompl Nat.prime_two hn).pow_left (n.factorization 2)
    have prod := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
    rw [Nat.ordProj_mul_ordCompl_eq_self, hs, sigma_one_apply_prime_pow Nat.prime_two] at prod
    change 3*n = (∑ i ∈ Finset.range (n.factorization 2+1), 2^i) * ArithmeticFunction.sigma 1 m at prod
    rw [ha, show (∑ i ∈ Finset.range (9+1), (2:ℕ)^i) = 1023 by decide] at prod
    refine ⟨341, ?_⟩
    omega
  have hmfac : m.factorization p = n.factorization p := by
    change (n / 2 ^ n.factorization 2).factorization p = _
    exact congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_ordCompl n 2) |>.trans
      (Finsupp.erase_ne hne)
  have hc := (Nat.coprime_ordCompl hp hm).pow_left (m.factorization p)
  have prod := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc
  rw [Nat.ordProj_mul_ordCompl_eq_self, sigma_one_apply_prime_pow hp] at prod
  apply dvd_trans _ hmdiv
  rw [prod, ← hmfac]
  exact dvd_mul_right _ _

lemma subBlock {p j m : ℕ} (hp : 1 < p) (hj : j ∣ m) :
    (∑ i ∈ Finset.range j, p^i) ∣ (∑ i ∈ Finset.range m, p^i) := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hp)
  rw [geom_sum_mul_of_one_le hp.le, geom_sum_mul_of_one_le hp.le]
  exact Nat.pow_sub_one_dvd_pow_sub_one p hj

lemma chainLink {n p : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h5 : ¬5 ∣ n) (ha : n.factorization 2 = 9)
    (hsmall : ∀ q ∈ n.primeFactors, q < 24 ∨ q = 31) (hcase : p = 11 ∨ p = 19)
    (hpn : p ∣ n) : (∑ i ∈ Finset.range 3, p^i) ∣ n := by
  have hp : p.Prime := by rcases hcase with rfl | rfl <;> decide
  have hn : n ≠ 0 := by omega
  let m := n.factorization p + 1
  have hm : 2 ≤ m := Nat.succ_le_succ (hp.factorization_pos_of_dvd hn hpn)
  let S := ∑ i ∈ Finset.range m, p^i
  have hd : S ∣ n := oddBlock h hs ha hp (by omega)
  have ho : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hu := (subBlock hp.one_lt (even_iff_two_dvd.mp he)).trans hd
    simp at hu
    rcases hcase with rfl | rfl <;> norm_num at hu <;> omega
  have hSodd : Odd S := by
    have hodd : Odd p := by rcases hcase with rfl | rfl <;> decide
    have same (t : ℕ) : (∑ i ∈ Finset.range t, p^i) ≡ t [MOD 2] := by
      induction t with
      | zero => simp [Nat.ModEq]
      | succ t ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (show p^t ≡ 1 [MOD 2] from Nat.odd_iff.mp (hodd.pow : Odd (p^t)))
    exact Nat.odd_iff.mpr ((same m).trans (show m ≡ 1 [MOD 2] from Nat.odd_iff.mp ho))
  have hSl : 1 < S := by
    have sub := Finset.sum_le_sum_of_subset (f := fun i => p^i) (Finset.range_mono hm)
    simp [Finset.sum_range_succ] at sub
    unfold S
    exact lt_of_lt_of_le (by have := hp.one_lt; omega) sub
  obtain ⟨q,hq,hqs⟩ := Nat.exists_prime_and_dvd hSl.ne'
  have hqn := hqs.trans hd
  have hpow : p^m ≡ 1 [MOD q] := by
    have hv := dvd_mul_of_dvd_left hqs (p-1)
    unfold S at hv
    rw [geom_sum_mul_of_one_le hp.one_lt.le] at hv
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ p^m from pow_pos hp.pos _)).mpr hv).symm
  have hne : q ≠ p := by
    intro eq
    subst q
    have hh : p ∣ p^m := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((hpow.dvd_iff dvd_rfl).mp hh)
  have htwo : q ≠ 2 := by
    intro eq
    subst q
    have hh := hSodd.of_dvd_nat hqs
    exact (by decide : ¬ Odd 2) hh
  have hm3 := testorders hcase hq htwo (by intro e; subst q; omega)
    (by intro e; subst q; contradiction)
    (hsmall q (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩)) hne ho hpow
  exact (subBlock hp.one_lt hm3).trans hd

theorem evenFiveTriply {n : ℕ} (h : 1 < n ∧ ¬3 ∣ n) (hs : ArithmeticFunction.sigma 1 n = 3*n)
    (h5 : ¬5 ∣ n) (h2 : 2 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hcnt
  have hc : n.primeFactors.card ≤ 6 := by omega
  obtain ⟨ha,hp⟩ := narrow h hs h5 h2 hc
  obtain ⟨h9,h11,hsmall⟩ := small9 h hs h5 h2 hc (restrict2 h hs h5 ha hp)
  have h19 : 19 ∣ n :=
    dvd_trans (by decide : 19 ∣ (∑ i ∈ Finset.range 3, (11:ℕ)^i))
      (chainLink h hs h5 h9 hsmall (.inl rfl) h11)
  have h3 : 3 ∣ n :=
    dvd_trans (by decide : 3 ∣ (∑ i ∈ Finset.range 3, (19:ℕ)^i))
      (chainLink h hs h5 h9 hsmall (.inr rfl) h19)
  omega

/-- Every triply perfect number coprime to 15 has at least seven distinct prime divisors. -/
theorem triplyCoprime {n : ℕ} (hn : 1 < n) (h3 : ¬3 ∣ n) (h5 : ¬5 ∣ n)
    (hs : ArithmeticFunction.sigma 1 n = 3*n) : 7 ≤ n.primeFactors.card := by
  by_cases h2 : 2 ∣ n
  · exact evenFiveTriply ⟨hn,h3⟩ hs h5 h2
  · have ho := Nat.not_even_iff_odd.mp (show ¬Even n by simpa only [even_iff_two_dvd] using h2)
    exact (prefixBound hn hs 5 true (fun _ => ho) h3 h5 3 29 7 0 le_rfl (by decide +kernel)).1

/-- Triply perfect numbers with residue 5, after eliminating every support of size at most six. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →
    7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

/-- Higher indices with residue 5. The last condition supplies the whole
sequence of stronger prime bounds for odd candidates. -/
def H2 : Prop :=
  ∀ n k : ℕ, n % 9 = 5 → ¬5 ∣ n → ArithmeticFunction.sigma 1 n = k*n →
    3 ∣ k → 6 ≤ k → (Odd n → Even k) →
    98 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 541 ≤ p) → 10^218 ≤ n →
    (Odd n → ∀ b : ℕ, let T := (Finset.range b).filter (fun p => Nat.Prime p ∧ p ≠ 3 ∧ p ≠ 5 ∧ (true = true → p ≠ 2));
      (∏ p ∈ T, p) ≤ k * (∏ p ∈ T, (p-1)) →
        T.card < n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, b ≤ p) ∧
        b * (∏ p ∈ T, p) ≤ n) → False

/-- Odd numbers with residue 7, including the odd perfect case. -/
def H3 : Prop :=
  ∀ n k : ℕ, n % 9 = 7 → ¬7 ∣ n → Odd n → ArithmeticFunction.sigma 1 n = k*n →
    2 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    11 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 43 ≤ p) → 311494317420715 ≤ n →
    (3 ≤ k → 67 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^138 ≤ n) → False

/-- Even numbers with residue 7. The bound of six includes the
triply perfect case via the exact divisor sum of the power of two. -/
def H4 : Prop :=
  ∀ n k : ℕ, n % 9 = 7 → ¬7 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = k*n →
    3 ≤ k → (¬9 ∣ k → ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    6 ≤ n.primeFactors.card →
    (4 ≤ k → 12 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 43 ≤ p) ∧ 622988634841430 ≤ n) →
    (5 ≤ k → 29 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 127 ≤ p) ∧ 10^47 ≤ n) →
    (6 ≤ k → 68 ≤ n.primeFactors.card ∧ (∃ p ∈ n.primeFactors, 349 ≤ p) ∧ 10^139 ≤ n) → False

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064807_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n _ hd hperf _
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm n k] at hk
  constructor
  · intro h
    by_contra h5
    have hn : 1 < n := by omega
    have h3n : ¬3 ∣ n := by omega
    have hk2 := idx_two hn hk
    have h3k := three_dvd (by omega : n % 3 = 2) hk
    have hev := fun (ho : Odd n) => idx_even (by omega : n % 3 = 2) ho hk
    by_cases hke : k = 3
    · subst k
      have he : 2 ∣ n := by
        by_contra hh
        exact (by decide : ¬Even 3) (hev (Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hh)))
      have hc := triplyCoprime hn h3n h5 hk
      let T := (Finset.range 23).filter (fun p => Nat.Prime p ∧ p ≠ 3 ∧ p ≠ 5)
      have ct : T.card = 6 := by decide
      have gap : T.card < n.primeFactors.card := by omega
      have cut (p : ℕ) (hp : p ∈ n.primeFactors) (ht : p ∉ T) : 23 ≤ p := by
        by_contra! hlt
        have div := Nat.dvd_of_mem_primeFactors hp
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.prime_of_mem_primeFactors hp,
          fun e => h3n (e ▸ div), fun e => h5 (e ▸ div)⟩)
      obtain ⟨q,hq,hqt⟩ := Finset.exists_mem_notMem_of_card_lt_card gap
      have size := size_barrier T (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) cut gap
      rw [show 23 * (∏ p ∈ T, p) = 14872858 by decide] at size
      exact h1 n h h5 he hk hc ⟨q,hq,cut q hq hqt⟩ size
    · have hk6 : 6 ≤ k := by omega
      obtain ⟨hc,hp,hs⟩ := prefixBound hn hk 5 false (by simp) h3n h5
        6 541 98 (10^218) hk6 (by decide +kernel)
      exact h2 n k h h5 hk h3k hk6 hev hc hp hs (fun ho => sieve hn hk 5 true (fun _ => ho) h3n h5)
  · intro h
    by_contra h7
    have hn : 1 < n := by omega
    have h3n : ¬3 ∣ n := by omega
    have hk2 := idx_two hn hk
    have ev := fun (h9 : ¬9 ∣ k) (p : ℕ) (hp : p.Prime) (hr : p % 3 = 2) =>
      factor_even h hk h9 hp hr
    by_cases ho : Odd n
    · obtain ⟨hc,hp,hs⟩ := prefixBound hn hk 7 true (fun _ => ho) h3n h7
        2 43 11 311494317420715 hk2 (by decide +kernel)
      exact h3 n k h h7 ho hk hk2 ev hc hp hs (fun hk3 =>
        prefixBound hn hk 7 true (fun _ => ho) h3n h7 3 349 67 (10^138) hk3 (by decide +kernel))
    · have he : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
      have hk3 : 3 ≤ k := by
        have hne : k ≠ 2 := by
          intro heq
          exact (hperf.resolve_left ho) (by rw [hk, heq])
        omega
      have fourth := fun (h4k : 4 ≤ k) =>
        prefixBound hn hk 7 false (by simp) h3n h7 4 43 12 622988634841430 h4k (by decide +kernel)
      have hc : 6 ≤ n.primeFactors.card := by
        by_cases hh : k = 3
        · subst k
          exact evenSevenTriply h hk h7 he
        · exact le_trans (by decide : 6 ≤ 12) (fourth (by omega)).1
      exact h4 n k h h7 he hk hk3 ev hc fourth
        (fun hk5 => prefixBound hn hk 7 false (by simp) h3n h7 5 127 29 (10^47) hk5 (by decide +kernel))
        (fun hk6 => prefixBound hn hk 7 false (by simp) h3n h7 6 349 68 (10^139) hk6 (by decide +kernel))

end OMA.R_oeis_a064807_R1_H3_R1_H2_R1
