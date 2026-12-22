import OMAStatements.S_oeis_a331343

-- Reduction oeis-a331343.R1 of A331343: a(n) = lcm(1,2,...,n) * Sum_{k=1..n} (2^(k-1) - 1) / k.
-- Credit: @tch1001
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a331343_R1

open Finset OMA.S_oeis_a331343

lemma term_odd (n : ℕ) (hn : 2 ≤ n) : Odd (a n) := by
  let b := Nat.log 2 n
  let d := 2 ^ b
  let s := Finset.Icc 1 n
  let L := Nat.lcmUpto n
  let w := fun k : ℕ => L / k * (2 ^ (k - 1) - 1)
  have hb : 0 < b := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn : 2 ^ 1 ≤ n)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hd2 : 2 ≤ d := by
    change 2 ^ 1 ≤ 2 ^ b
    exact Nat.pow_le_pow_right (by decide) hb
  have hdn : d ≤ n := Nat.pow_log_le_self _ (by omega)
  have hnb : n < 2 * d := by simpa [d, b, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hdmem : d ∈ s := Finset.mem_Icc.mpr ⟨hdpos, hdn⟩
  have hdiv (k : ℕ) (hk : k ∈ s) : k ∣ L := Finset.dvd_lcm (f := id) hk
  have hfac (k : ℕ) (hk : k ∈ s) : (L / k).factorization 2 = b - k.factorization 2 := by
    rw [Nat.factorization_div (hdiv k hk), Finsupp.tsub_apply, Nat.factorization_lcmUpto _ Nat.prime_two]
  have hquot (k : ℕ) (hk : k ∈ s) : L / k ≠ 0 := by
    have hkpos := (Finset.mem_Icc.mp hk).1
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) (hdiv k hk)) hkpos)
  have heven : 2 ∣ ∑ k ∈ s.erase d, w k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
    apply dvd_mul_of_dvd_left _ _
    apply Nat.dvd_of_factorization_pos (p := 2)
    rw [hfac k hks]
    have hlt : k.factorization 2 < b := by
      by_contra! hge
      have kpos := (Finset.mem_Icc.mp hks).1
      have kle := (Finset.mem_Icc.mp hks).2
      obtain ⟨m, hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mpr hge
      change k = d * m at hm
      have hm2 : m < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left d h
        omega
      interval_cases m <;> simp_all
    omega
  have hodd : Odd (L / d) := by
    rw [Nat.odd_iff]
    have ht : ¬ 2 ∣ L / d := by
      intro hh
      have h := Nat.prime_two.factorization_pos_of_dvd (hquot d hdmem) hh
      rw [hfac d hdmem, Nat.factorization_pow_self Nat.prime_two] at h
      omega
    omega
  have hw : Odd (w d) := by
    apply hodd.mul
    have hh : Even (2 ^ (d - 1)) := (even_two (α := ℕ)).pow_of_ne_zero (by omega)
    have hpos : 0 < 2 ^ (d - 1) := by positivity
    rw [Nat.even_iff] at hh
    rw [Nat.odd_iff]
    omega
  change Odd (∑ k ∈ s, w k)
  rw [← s.sum_erase_add w hdmem]
  exact (even_iff_two_dvd.mpr heven).add_odd hw

/-- On a proper odd prime power it suffices to use the numerator of the
unscaled rational sum. Its LCM contributes exactly e factors of p. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → Odd p → 2 ≤ e →
  let s : ℚ≥0 := ∑ k ∈ Icc 1 (p ^ e), ((2 ^ (k - 1) - 1 : ℕ) : ℚ≥0) / k
  ¬ p ^ (2 * e) ∣ s.num

/-- With at least two prime factors, look for a local obstruction. Only
indices whose denominators reach the top 3*v_p(n) valuation levels enter. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n → ¬ IsPrimePow n →
  ∃ p ∈ n.primeFactors,
    let m := 3 * n.factorization p
    ¬ p ^ m ∣ ∑ k ∈ (Icc 1 n).filter (fun k => p.log n < k.factorization p + m),
      (Nat.lcmUpto n / k) * (2 ^ (k - 1) - 1)

lemma clear_weights (n : ℕ) :
    (a n : ℚ≥0) = (Nat.lcmUpto n : ℚ≥0) *
      ∑ k ∈ Icc 1 n, ((2 ^ (k - 1) - 1 : ℕ) : ℚ≥0) / k := by
  unfold a
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hd : k ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) hk
  change (((Nat.lcmUpto n / k) * _ : ℕ) : ℚ≥0) = _
  rw [Nat.cast_mul, Nat.cast_div_charZero hd]
  ring

lemma local_filter (n p m : ℕ) (hp : p.Prime) (hv : p ^ m ∣ a n) :
    p ^ m ∣ ∑ k ∈ (Icc 1 n).filter (fun k => p.log n < k.factorization p + m),
      (Nat.lcmUpto n / k) * (2 ^ (k - 1) - 1) := by
  let s := Icc 1 n
  let f := fun k : ℕ => (Nat.lcmUpto n / k) * (2 ^ (k - 1) - 1)
  let P := fun k : ℕ => p.log n < k.factorization p + m
  change p ^ m ∣ ∑ k ∈ s.filter P, f k
  have hrest : p ^ m ∣ ∑ k ∈ s.filter (fun k => ¬ P k), f k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hks, hsmall⟩ := Finset.mem_filter.mp hk
    change ¬ p.log n < k.factorization p + m at hsmall
    have hd : k ∣ Nat.lcmUpto n := Finset.dvd_lcm (f := id) hks
    have hpos := (Finset.mem_Icc.mp hks).1
    have hq := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) hd) hpos
    apply dvd_mul_of_dvd_left _ _
    apply (hp.pow_dvd_iff_le_factorization hq.ne').mpr
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_lcmUpto n hp]
    omega
  apply (Nat.dvd_add_iff_left hrest).mpr
  rw [Finset.sum_filter_add_sum_filter_not]
  exact hv

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331343.main := by
  intro hpow hmixed n hn hd
  have ha := term_odd n (by omega)
  have ha0 : a n ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hodd : Odd n := by
    by_contra hh
    have he : 2 ∣ n := by simpa [← even_iff_two_dvd] using hh
    have hd2 : 2 ∣ a n := he.trans ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd)
    rw [Nat.odd_iff] at ha
    omega
  have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (by omega : n ≠ 0)) ha0).mpr hd
  have hval (p : ℕ) : 3 * n.factorization p ≤ (a n).factorization p := by
    simpa [Nat.factorization_pow] using hfac p
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    by_cases he1 : e = 1
    · simpa [he1] using hp
    have hop : Odd p := by
      by_contra hh
      have hev : Even p := by simpa using hh
      have h := hev.pow_of_ne_zero he.ne'
      rw [Nat.even_iff] at h
      rw [Nat.odd_iff] at hodd
      omega
    let s : ℚ≥0 := ∑ k ∈ Icc 1 (p ^ e), ((2 ^ (k - 1) - 1 : ℕ) : ℚ≥0) / k
    have hEq : a (p ^ e) * s.den = Nat.lcmUpto (p ^ e) * s.num := by
      have h := clear_weights (p ^ e)
      change (a (p ^ e) : ℚ≥0) = (Nat.lcmUpto (p ^ e) : ℚ≥0) * s at h
      have hr := NNRat.num_div_den s
      have hrat : (a (p ^ e) : ℚ≥0) * s.den = (Nat.lcmUpto (p ^ e) : ℚ≥0) * s.num := by
        rw [h, mul_assoc]
        congr 1
        exact (eq_div_iff (by exact_mod_cast s.den_pos.ne' : (s.den : ℚ≥0) ≠ 0)).mp hr.symm
      exact_mod_cast hrat
    have hnum : s.num ≠ 0 := by
      intro heq
      simp [heq, ha0, s.den_pos.ne'] at hEq
    have hfe := congrArg (fun x : ℕ => x.factorization p) hEq
    simp only [Nat.factorization_mul ha0 s.den_pos.ne',
      Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hnum, Finsupp.add_apply,
      Nat.factorization_lcmUpto _ hp, Nat.log_pow hp.one_lt] at hfe
    have hv := hval p
    rw [Nat.factorization_pow_self hp] at hv
    apply False.elim
    apply hpow p e hp hop (by omega)
    exact (hp.pow_dvd_iff_le_factorization hnum).mpr (by omega)
  · obtain ⟨p, hp, hx⟩ := hmixed n hn hodd hpp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hv := (hpr.pow_dvd_iff_le_factorization ha0).mpr (hval p)
    exact False.elim (hx (local_filter n p _ hpr hv))

end OMA.R_oeis_a331343_R1
