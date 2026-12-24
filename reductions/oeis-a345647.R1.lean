import OMAStatements.S_oeis_a345647

-- Reduction oeis-a345647.R1 of A345647 (the weak form of Grimm's conjecture: if there is no prime
-- in [n+1, n+k], then (n+1)(n+2)...(n+k) has at least k distinct prime factors; Erdos-Selfridge 1971).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the whole statement whenever n + 1 > (k - 1)!, and in that
-- range without using that the interval has no prime.
-- Idea (Sylvester-Erdos counting): every prime p <= k divides one of k consecutive integers, and a
-- term with a prime factor q > k gives a prime that divides no other term, so the product has at
-- least pi(k) + (number of terms that are not k-smooth) distinct prime factors (theorem omega_ge).
-- For each prime p <= k remove one term where p has the largest exponent. For every j the other
-- terms contain at most (k-1)/p^j multiples of p^j, so by Legendre's formula the product of the
-- remaining k-smooth terms divides (k-1)!. Hence if n + 1 > (k-1)! at most pi(k) terms are k-smooth
-- (theorem smooth_card_le), and the bound k follows.
-- What is left is the range n + 1 <= (k-1)!, i.e. prime gaps of length about log n / log log n or
-- more, split at 1.9 * 10^10:
-- H1: n < 1.9 * 10^10 (Grimm's conjecture, which implies this, was checked for these n by
--     Laishram and Shorey).
-- H2: n >= 1.9 * 10^10 (open).

namespace OMA.R_oeis_a345647_R1

open OMA.S_oeis_a345647

/-- The range n + 1 <= (k - 1)! with n below 1.9 * 10^10. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n + 1 ≤ Nat.factorial (k - 1) → n < 19000000000 → A n k = 0 →
    k ≤ (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card

/-- The range n + 1 <= (k - 1)! with n at least 1.9 * 10^10. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n + 1 ≤ Nat.factorial (k - 1) → 19000000000 ≤ n → A n k = 0 →
    k ≤ (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card

/-- A set of numbers in [a, a + L] that are all congruent modulo q has at most L / q + 1 elements. -/
theorem card_le_of_dvd (s : Finset ℕ) (q a L c : ℕ)
    (hs : ∀ i ∈ s, a ≤ i ∧ i ≤ a + L) (hd : ∀ i ∈ s, q ∣ c + i) : s.card ≤ L / q + 1 := by
  rcases s.eq_empty_or_nonempty with h | hne
  · simp [h]
  set m := s.min' hne with hm
  have hms : m ∈ s := Finset.min'_mem s hne
  have hmle : ∀ i ∈ s, m ≤ i := fun i hi => Finset.min'_le s i hi
  have key : ∀ i ∈ s, i = m + q * ((i - m) / q) := by
    intro i hi
    have h1 : q ∣ (c + i) - (c + m) := Nat.dvd_sub (hd i hi) (hd m hms)
    have h2 : (c + i) - (c + m) = i - m := by omega
    rw [h2] at h1
    have h3 := Nat.mul_div_cancel' h1
    have h4 := hmle i hi
    omega
  have hcard : s.card ≤ (Finset.range (L / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (i - m) / q)
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio]
      have h1 := hs i hi
      have h2 := hs m hms
      have h3 : i - m ≤ L := by omega
      have h4 : (i - m) / q ≤ L / q := Nat.div_le_div_right h3
      omega
    · intro i hi j hj hij
      have e1 := key i hi
      have e2 := key j hj
      simp only at hij
      rw [e1, e2, hij]
  simpa using hcard

/-- Removing a term where p has the largest exponent leaves at most (k-1)/p^j multiples of p^j. -/
theorem card_pow_dvd_le (n k p j i0 : ℕ) (hp : p.Prime) (hi0 : i0 ∈ Finset.Icc 1 k)
    (hmax : ∀ i ∈ Finset.Icc 1 k, (n + i).factorization p ≤ (n + i0).factorization p)
    (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 k) (hT0 : i0 ∉ T) :
    (T.filter (fun i => p ^ j ∣ n + i)).card ≤ (k - 1) / p ^ j := by
  rcases (T.filter (fun i => p ^ j ∣ n + i)).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · simp [h]
  have ht' := Finset.mem_filter.mp ht
  have htI := hT ht'.1
  have hti : 1 ≤ t := (Finset.mem_Icc.mp htI).1
  have h1 : j ≤ (n + t).factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp ht'.2
  have hi0' : 1 ≤ i0 := (Finset.mem_Icc.mp hi0).1
  have h2 : p ^ j ∣ n + i0 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (le_trans h1 (hmax t htI))
  set M := (Finset.Icc 1 k).filter (fun i => p ^ j ∣ n + i) with hM
  have hsub : insert i0 (T.filter (fun i => p ^ j ∣ n + i)) ⊆ M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hi0, h2⟩
    · have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hT hx'.1, hx'.2⟩
  have hnot : i0 ∉ T.filter (fun i => p ^ j ∣ n + i) := fun h => hT0 (Finset.mem_filter.mp h).1
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc1
  have hc2 : M.card ≤ (k - 1) / p ^ j + 1 := by
    apply card_le_of_dvd M (p ^ j) 1 (k - 1) n
    · intro i hi
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      omega
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
  omega

/-- The exponent of p in the product of the terms other than one of largest p-exponent is at most
its exponent in (k-1)! (Erdos' form of Legendre's formula). -/
theorem factorization_prod_le (n k p i0 : ℕ) (hp : p.Prime) (hi0 : i0 ∈ Finset.Icc 1 k)
    (hmax : ∀ i ∈ Finset.Icc 1 k, (n + i).factorization p ≤ (n + i0).factorization p)
    (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 k) (hT0 : i0 ∉ T) :
    (∏ i ∈ T, (n + i)).factorization p ≤ (Nat.factorial (k - 1)).factorization p := by
  have hpos : ∀ i ∈ T, n + i ≠ 0 := by
    intro i hi
    have := (Finset.mem_Icc.mp (hT hi)).1
    omega
  set B := n + k + 1 with hB
  have hlt : ∀ i ∈ T, n + i < p ^ B := by
    intro i hi
    have h1 := (Finset.mem_Icc.mp (hT hi)).2
    have h2 : n + i < 2 ^ B := lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by norm_num))
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp.two_le B)
  rw [Nat.factorization_prod hpos, Finsupp.finsetSum_apply]
  have e1 : ∀ i ∈ T, (n + i).factorization p =
      ∑ j ∈ Finset.Ico 1 B, if p ^ j ∣ n + i then 1 else 0 := by
    intro i hi
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.pos_of_ne_zero (hpos i hi)) (hlt i hi),
      Finset.card_filter]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have hlog : Nat.log p (k - 1) < B := lt_of_le_of_lt (Nat.log_le_self p (k - 1)) (by omega)
  rw [Nat.factorization_factorial hp hlog]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.card_filter]
  exact card_pow_dvd_le n k p j i0 hp hi0 hmax T hT hT0

/-- The set of i in [1, k] for which n + i is k-smooth. -/
theorem smooth_card_le (n k : ℕ) (hk : 1 ≤ k) (hn : Nat.factorial (k - 1) < n + 1) :
    ((Finset.Icc 1 k).filter (fun i => ∀ q ∈ (n + i).primeFactors, q ≤ k)).card ≤
      ((Finset.range (k + 1)).filter Nat.Prime).card := by
  classical
  set S := (Finset.Icc 1 k).filter (fun i => ∀ q ∈ (n + i).primeFactors, q ≤ k) with hS
  set P := (Finset.range (k + 1)).filter Nat.Prime with hP
  have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hk⟩⟩
  have hex : ∀ p : ℕ, ∃ i0 ∈ Finset.Icc 1 k,
      ∀ i ∈ Finset.Icc 1 k, (n + i).factorization p ≤ (n + i0).factorization p :=
    fun p => Finset.exists_max_image _ _ hne
  choose g hg hgmax using hex
  set T := S \ P.image g with hT
  by_contra hcon
  push Not at hcon
  have hcardT : 0 < T.card := by
    have h1 : S.card ≤ T.card + (P.image g).card := Finset.card_le_card_sdiff_add_card
    have h2 : (P.image g).card ≤ P.card := Finset.card_image_le
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcardT
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hTI : T ⊆ Finset.Icc 1 k := fun x hx => (Finset.mem_filter.mp (hTS hx)).1
  have hpos : ∀ i ∈ T, n + i ≠ 0 := by
    intro i hi
    have := (Finset.mem_Icc.mp (hTI hi)).1
    omega
  have hprod0 : (∏ i ∈ T, (n + i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hdvd : (∏ i ∈ T, (n + i)) ∣ Nat.factorial (k - 1) := by
    rw [← Nat.factorization_le_iff_dvd hprod0 (Nat.factorial_ne_zero _)]
    intro p
    by_cases hpk : p.Prime ∧ p ≤ k
    · apply factorization_prod_le n k p (g p) hpk.1 (hg p) (hgmax p) T hTI
      intro hgT
      have : g p ∈ P.image g :=
        Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpk.1⟩)
      exact (Finset.mem_sdiff.mp hgT).2 this
    · have hzero : (∏ i ∈ T, (n + i)).factorization p = 0 := by
        rw [Nat.factorization_prod hpos, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hpp : p.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hdiv
          have hsm := (Finset.mem_filter.mp (hTS hi)).2
          have hmem : p ∈ (n + i).primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hdiv, hpos i hi⟩
          exact hpk ⟨hpp, hsm p hmem⟩
        · exact Nat.factorization_eq_zero_of_not_prime _ hpp
      rw [hzero]
      exact Nat.zero_le _
  have hle1 : n + t ≤ ∏ i ∈ T, (n + i) :=
    Finset.single_le_prod' (fun i hi => Nat.one_le_iff_ne_zero.mpr (hpos i hi)) ht
  have hle2 : (∏ i ∈ T, (n + i)) ≤ Nat.factorial (k - 1) :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  have ht1 := (Finset.mem_Icc.mp (hTI ht)).1
  omega

/-- The product of k consecutive integers has at least pi(k) + (number of terms that are not
k-smooth) distinct prime factors. -/
theorem omega_ge (n k : ℕ) :
    ((Finset.range (k + 1)).filter Nat.Prime).card +
      ((Finset.Icc 1 k).filter (fun i => ¬ ∀ q ∈ (n + i).primeFactors, q ≤ k)).card ≤
      (∏ x ∈ Finset.Icc 1 k, (n + x)).primeFactors.card := by
  classical
  set P := (Finset.range (k + 1)).filter Nat.Prime with hP
  set N := (Finset.Icc 1 k).filter (fun i => ¬ ∀ q ∈ (n + i).primeFactors, q ≤ k) with hN
  set Q := ∏ x ∈ Finset.Icc 1 k, (n + x) with hQ
  have hpos : ∀ i ∈ Finset.Icc 1 k, n + i ≠ 0 := by
    intro i hi
    have := (Finset.mem_Icc.mp hi).1
    omega
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hex : ∀ i ∈ N, ∃ q, q ∈ (n + i).primeFactors ∧ k < q := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    push Not at h
    exact h
  choose! h hhmem hhgt using hex
  have hPsub : P ⊆ Q.primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
    have hpp := hp'.2
    have hmod : n % p < p := Nat.mod_lt n hpp.pos
    have hi : p - n % p ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdiv : p ∣ n + (p - n % p) := by
      have e : n + (p - n % p) = p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [e]
      exact Dvd.intro _ rfl
    exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hdiv (Finset.dvd_prod_of_mem _ hi), hQ0⟩
  have hIsub : N.image h ⊆ Q.primeFactors := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hm := Nat.mem_primeFactors.mp (hhmem i hi)
    have hiI := (Finset.mem_filter.mp hi).1
    exact Nat.mem_primeFactors.mpr ⟨hm.1, dvd_trans hm.2.1 (Finset.dvd_prod_of_mem _ hiI), hQ0⟩
  have hinj : Set.InjOn h N := by
    intro i hi j hj hij
    have hi' := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
    have hdi := (Nat.mem_primeFactors.mp (hhmem i hi)).2.1
    have hdj := (Nat.mem_primeFactors.mp (hhmem j hj)).2.1
    rw [hij] at hdi
    have hgt := hhgt j hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hd : h j ∣ (n + j) - (n + i) := Nat.dvd_sub hdj hdi
      have hpos' : 0 < (n + j) - (n + i) := by omega
      have := Nat.le_of_dvd hpos' hd
      omega
    · have hd : h j ∣ (n + i) - (n + j) := Nat.dvd_sub hdi hdj
      have hpos' : 0 < (n + i) - (n + j) := by omega
      have := Nat.le_of_dvd hpos' hd
      omega
  have hdisj : Disjoint P (N.image h) := by
    rw [Finset.disjoint_left]
    intro q hqP hqI
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hqI
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hqP).1)
    have h2 := hhgt i hi
    omega
  have hcardI : (N.image h).card = N.card := Finset.card_image_of_injOn hinj
  have := Finset.card_le_card (Finset.union_subset hPsub hIsub)
  rw [Finset.card_union_of_disjoint hdisj, hcardI] at this
  exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345647.main := by
  intro h1 h2 n k hn hk hA
  by_cases hbig : Nat.factorial (k - 1) < n + 1
  · have hs := smooth_card_le n k hk hbig
    have ho := omega_ge n k
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 k) (fun i => ∀ q ∈ (n + i).primeFactors, q ≤ k)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hsplit
    omega
  · push Not at hbig
    rcases lt_or_ge n 19000000000 with hlt | hge
    · exact h1 n k hn hk hbig hlt hA
    · exact h2 n k hn hk hbig hge hA

end OMA.R_oeis_a345647_R1
