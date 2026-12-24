import OMAStatements.S_factorial_separation_from_perfect_powers

-- Reduction factorial-separation-from-perfect-powers.R1 (Krasniqi's factorial separation conjecture,
-- arXiv 2610.25661: |n! - m^k| > n for all n >= 8 and m, k >= 2).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- * n! is never a perfect power for n >= 2 (Bertrand: a prime p with n/2 < p <= n divides n! once);
-- * structure of a near miss (theorem near_miss_structure): if 1 <= d <= n and m^k = n! + d or
--   n! = m^k + d, then d is a perfect k-th power or a prime p with n/2 < p <= n. For a prime p with
--   2p <= n, Legendre's formula gives v_p(d) < v_p(n!), so v_p(m^k) = v_p(d) and k divides v_p(d);
--   a prime p > n/2 dividing d forces d = p because d <= n < 2p;
-- * n! is never x^2 + y^2 with 1 <= y^2 <= n (3-adic descent: v_3(y^2) < v_3(n!), and a sum of two
--   squares divisible by 3 has both terms divisible by 3), so m^k + a^k = n! with k even and
--   a^k <= n is impossible.
-- What is left:
-- H1: prime displacements: n! + p and n! - p are not k-th powers for primes n/2 < p <= n.
-- H2: power displacements: n! + a^k is not a k-th power (this contains Brocard's problem
--     n! + 1 = m^2), and for odd k, n! - a^k is not a k-th power (1 <= a^k <= n).

namespace OMA.R_factorial_separation_from_perfect_powers_R1

open OMA.S_factorial_separation_from_perfect_powers

/-- Prime displacements. -/
def H1 : Prop :=
  ∀ n m k p : ℕ, 8 ≤ n → 2 ≤ m → 2 ≤ k → p.Prime → n < 2 * p → p ≤ n →
    m ^ k ≠ Nat.factorial n + p ∧ m ^ k + p ≠ Nat.factorial n

/-- Perfect-power displacements (above the factorial, and below it for odd exponents). -/
def H2 : Prop :=
  ∀ n m k a : ℕ, 8 ≤ n → 2 ≤ m → 2 ≤ k → 1 ≤ a → a ^ k ≤ n →
    m ^ k ≠ Nat.factorial n + a ^ k ∧ (Odd k → m ^ k + a ^ k ≠ Nat.factorial n)

/-- Legendre: for a prime p with 2p <= n and 1 <= d <= n, the exponent of p in d is smaller
than its exponent in n!. -/
theorem fact_lt (n p d : ℕ) (hp : p.Prime) (h2p : 2 * p ≤ n) (hd0 : d ≠ 0) (hdn : d ≤ n) :
    d.factorization p < (Nat.factorial n).factorization p := by
  set e := d.factorization p with he
  have hpe : p ^ e ≤ n := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.ordProj_dvd d p)) hdn
  have hen : e < n := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) hpe
  have hlog : Nat.log p n < n + 1 := lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
  rw [Nat.factorization_factorial hp hlog]
  have hterm : ∀ i ∈ Finset.Ico 1 (e + 1), 1 ≤ n / p ^ i := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    apply Nat.div_pos _ (pow_pos hp.pos i)
    exact le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hpe
  have h1 : 2 ≤ n / p ^ 1 := by
    rw [pow_one, Nat.le_div_iff_mul_le hp.pos]
    omega
  have hsub : Finset.Ico 1 (e + 1) ⊆ Finset.Ico 1 (n + 1) := Finset.Ico_subset_Ico_right (by omega)
  have hmono : ∑ i ∈ Finset.Ico 1 (e + 1), n / p ^ i ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
    Finset.sum_le_sum_of_subset hsub
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · rw [he0]
    have hmem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) hmem
    omega
  · have hsplit : ∑ i ∈ Finset.Ico 1 (e + 1), n / p ^ i =
        n / p ^ 1 + ∑ i ∈ Finset.Ico 2 (e + 1), n / p ^ i := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hrest : (Finset.Ico 2 (e + 1)).card • 1 ≤ ∑ i ∈ Finset.Ico 2 (e + 1), n / p ^ i := by
      apply Finset.card_nsmul_le_sum
      intro i hi
      exact hterm i (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
        (Finset.mem_Ico.mp hi).2⟩)
    simp only [Nat.card_Ico, smul_eq_mul, mul_one] at hrest
    omega

/-- n! is not a perfect power for n >= 2. -/
theorem factorial_ne_pow (n m k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) : Nat.factorial n ≠ m ^ k := by
  intro h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := le_trans hle (Nat.mul_div_le n 2)
  have hnp : n < 2 * p := by omega
  have hlog : Nat.log p n < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
    rw [pow_two]
    omega
  have hv : (Nat.factorial n).factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm : m ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact Nat.factorial_ne_zero n h
  rw [h, Nat.factorization_pow] at hv
  simp only [Finsupp.smul_apply, smul_eq_mul] at hv
  have : k ∣ 1 := ⟨_, hv.symm⟩
  have := Nat.le_of_dvd one_pos this
  omega


/-- A number all of whose prime exponents are divisible by k is a k-th power. -/
theorem exists_pow_of_dvd_factorization (d k : ℕ) (hd : d ≠ 0)
    (h : ∀ p, k ∣ d.factorization p) : ∃ a, d = a ^ k := by
  refine ⟨d.factorization.prod (fun p e => p ^ (e / k)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.div_mul_cancel (h p)]

/-- Structure of a near miss: if 1 <= d <= n and m^k = n! + d or n! = m^k + d, then d is a k-th
power or a prime p with n/2 < p <= n. -/
theorem near_miss_structure (n m k d : ℕ) (hm : m ≠ 0) (hd0 : d ≠ 0) (hdn : d ≤ n)
    (hrel : m ^ k = Nat.factorial n + d ∨ Nat.factorial n = m ^ k + d) :
    (∃ a, d = a ^ k) ∨ (d.Prime ∧ n < 2 * d) := by
  by_cases hbig : ∃ p, p.Prime ∧ p ∣ d ∧ n < 2 * p
  · obtain ⟨p, hp, hpd, hnp⟩ := hbig
    obtain ⟨r, rfl⟩ := hpd
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hd0
    have hr1 : r = 1 := by
      by_contra hr
      have : 2 ≤ r := by omega
      have : p * 2 ≤ p * r := Nat.mul_le_mul_left p this
      omega
    subst hr1
    right
    rw [mul_one]
    exact ⟨hp, hnp⟩
  · push Not at hbig
    left
    apply exists_pow_of_dvd_factorization d k hd0
    intro p
    by_cases hpp : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime d hpp]
      exact dvd_zero k
    by_cases hpd : p ∣ d
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact dvd_zero k
    have h2p : 2 * p ≤ n := by
      have := hbig p hpp hpd
      omega
    set e := d.factorization p with he
    have hlt := fact_lt n p d hpp h2p hd0 hdn
    have hmk0 : m ^ k ≠ 0 := pow_ne_zero k hm
    have hf0 : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
    have hpe_d : p ^ e ∣ d := Nat.ordProj_dvd d p
    have hpe_f : p ^ e ∣ Nat.factorial n := (hpp.pow_dvd_iff_le_factorization hf0).mpr (le_of_lt hlt)
    have hpe1_f : p ^ (e + 1) ∣ Nat.factorial n := (hpp.pow_dvd_iff_le_factorization hf0).mpr hlt
    have hpe1_d : ¬ p ^ (e + 1) ∣ d := Nat.pow_succ_factorization_not_dvd hd0 hpp
    have hpe_m : p ^ e ∣ m ^ k := by
      rcases hrel with h | h
      · rw [h]
        exact dvd_add hpe_f hpe_d
      · have : m ^ k = Nat.factorial n - d := by omega
        rw [this]
        exact Nat.dvd_sub hpe_f hpe_d
    have hpe1_m : ¬ p ^ (e + 1) ∣ m ^ k := by
      intro hm1
      apply hpe1_d
      rcases hrel with h | h
      · have : d = m ^ k - Nat.factorial n := by omega
        rw [this]
        exact Nat.dvd_sub hm1 hpe1_f
      · have : d = Nat.factorial n - m ^ k := by omega
        rw [this]
        exact Nat.dvd_sub hpe1_f hm1
    have hv1 : e ≤ (m ^ k).factorization p := (hpp.pow_dvd_iff_le_factorization hmk0).mp hpe_m
    have hv2 : ¬ e + 1 ≤ (m ^ k).factorization p := fun h =>
      hpe1_m ((hpp.pow_dvd_iff_le_factorization hmk0).mpr h)
    have hv : (m ^ k).factorization p = e := by omega
    rw [Nat.factorization_pow] at hv
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact ⟨_, hv.symm⟩

/-- n! is never x^2 + y^2 with 1 <= y^2 <= n, for n >= 6. -/
theorem factorial_ne_sq_add_small_sq (n x y : ℕ) (hn : 6 ≤ n) (hy : y ≠ 0) (hyn : y ^ 2 ≤ n) :
    Nat.factorial n ≠ x ^ 2 + y ^ 2 := by
  intro h
  have h3 : Nat.Prime 3 := Nat.prime_three
  obtain ⟨t, y', hy', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy 3 (by norm_num)
  have hy2 : (3 ^ t * y') ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hlt := fact_lt n 3 ((3 ^ t * y') ^ 2) h3 (by omega) hy2 hyn
  have hv : ((3 ^ t * y') ^ 2).factorization 3 = 2 * t := by
    have hy'0 : y' ≠ 0 := by
      rintro rfl
      simp at hy
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (pow_ne_zero t (by norm_num)) hy'0, Finsupp.add_apply,
      Nat.Prime.factorization_pow h3, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hy', add_zero]
  rw [hv] at hlt
  have hf0 : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
  have hdvd1 : 3 ^ (2 * t + 1) ∣ Nat.factorial n := (h3.pow_dvd_iff_le_factorization hf0).mpr hlt
  have hdvd2 : 3 ^ (2 * t) ∣ x ^ 2 := by
    have : 3 ^ (2 * t) ∣ Nat.factorial n := dvd_trans (pow_dvd_pow 3 (by omega)) hdvd1
    have e : x ^ 2 = Nat.factorial n - (3 ^ t * y') ^ 2 := by omega
    rw [e]
    apply Nat.dvd_sub this
    rw [mul_pow, ← pow_mul, mul_comm t 2]
    exact dvd_mul_right _ _
  -- x = 3^t * x'
  have hx : 3 ^ t ∣ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact dvd_zero _
    have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have h1 := (h3.pow_dvd_iff_le_factorization hx0).mp hdvd2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact (h3.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  obtain ⟨x', rfl⟩ := hx
  have key : 3 ^ (2 * t) * 3 ∣ 3 ^ (2 * t) * (x' ^ 2 + y' ^ 2) := by
    rw [← pow_succ]
    have e : (3 ^ t * x') ^ 2 + (3 ^ t * y') ^ 2 = 3 ^ (2 * t) * (x' ^ 2 + y' ^ 2) := by ring
    rw [← e, ← h]
    exact hdvd1
  have k3 : 3 ∣ x' ^ 2 + y' ^ 2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by norm_num) _) key
  have hz : ((x' ^ 2 + y' ^ 2 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr k3
  have hy3 : ((y' : ℕ) : ZMod 3) ≠ 0 := fun h0 => hy' ((ZMod.natCast_eq_zero_iff _ 3).mp h0)
  push_cast at hz
  have : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → b = 0 := by decide
  exact hy3 (this _ _ hz)

theorem main : H1 → H2 → type_of% @OMA.S_factorial_separation_from_perfect_powers.main := by
  intro h1 h2 n m k hn hm hk
  by_contra hcon
  push Not at hcon
  rw [abs_le] at hcon
  obtain ⟨hlo, hhi⟩ := hcon
  have hm0 : m ≠ 0 := by omega
  rcases le_total (Nat.factorial n) (m ^ k) with hle | hle
  · -- above the factorial
    set d := m ^ k - Nat.factorial n with hd
    have hrel : m ^ k = Nat.factorial n + d := by omega
    have hdn : d ≤ n := by
      have : ((m ^ k : ℕ) : ℤ) ≤ (Nat.factorial n : ℤ) + n := by push_cast; linarith
      omega
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · exact factorial_ne_pow n m k (by omega) hk (by omega)
    rcases near_miss_structure n m k d hm0 (by omega) hdn (Or.inl hrel) with ⟨a, ha⟩ | ⟨hp, hnp⟩
    · have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · rw [zero_pow (by omega)] at ha
          omega
        · exact h
      exact (h2 n m k a hn hm hk ha1 (by omega)).1 (by rw [← ha]; exact hrel)
    · exact (h1 n m k d hn hm hk hp hnp hdn).1 hrel
  · -- below the factorial
    set d := Nat.factorial n - m ^ k with hd
    have hrel : Nat.factorial n = m ^ k + d := by omega
    have hdn : d ≤ n := by
      have : (Nat.factorial n : ℤ) ≤ ((m ^ k : ℕ) : ℤ) + n := by push_cast; linarith
      omega
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · exact factorial_ne_pow n m k (by omega) hk (by omega)
    rcases near_miss_structure n m k d hm0 (by omega) hdn (Or.inr hrel) with ⟨a, ha⟩ | ⟨hp, hnp⟩
    · have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · rw [zero_pow (by omega)] at ha
          omega
        · exact h
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
      · -- even exponent: a sum of two squares
        apply factorial_ne_sq_add_small_sq n (m ^ j) (a ^ j) (by omega) (pow_ne_zero j (by omega))
        · rw [← pow_mul, mul_comm, two_mul, ← hj, ← ha]
          exact hdn
        · rw [← pow_mul, ← pow_mul, mul_comm j 2, two_mul, ← hj, ← ha]
          exact hrel
      · exact (h2 n m k a hn hm hk ha1 (by omega)).2 hodd (by rw [← ha]; exact hrel.symm)
    · exact (h1 n m k d hn hm hk hp hnp hdn).2 hrel.symm

end OMA.R_factorial_separation_from_perfect_powers_R1
