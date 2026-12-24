import OMAStatements.S_oeis_a016578

-- Reduction oeis-a016578.R1 of the conjectured asymptotic density log(3/2) of Fouvry primes.
-- Proves unconditionally:
--   1. The exact unique-large-prime-factor decomposition of the Fouvry prime count into
--      small-factor (q^3 <= x^2) and large-factor (x^2 < q^3) sums.
--   2. Chebyshev's upper bound theta(n) <= n * log 4, Mertens' first theorem
--      |sum_{p <= n} (log p) / p - log n| <= 7, and Mertens' second theorem over the
--      Fouvry window: sum_{q <= x, x^2 < q^3} 1 / (q - 1) -> log(3/2).
-- Reduces main to two orthogonal analytic estimates:
--   H1: small-factor tail is o(pi(x)) (unconditionally provable via Brun-Titchmarsh).
--   H2: averaged prime-AP equidistribution over x^(2/3) < q <= x (open level-2/3 core).

namespace OMA.R_oeis_a016578_R1

open OMA.S_oeis_a016578

/-- The small-factor contribution (`q^3 <= x^2`) to the Fouvry prime count is `o(pi(x))`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun x : ℕ =>
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q ^ 3 ≤ x ^ 2),
        (((Finset.range (Nat.sqrt (q ^ 3) + 1)).filter
          (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ)) /
        ((Finset.range (x + 1)).filter Nat.Prime).card)
    Filter.atTop (nhds 0)

/-- Averaged equidistribution of primes `p <= x` in `1 mod q` over `x^(2/3) < q <= x`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun x : ℕ =>
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
        ((((Finset.range (x + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ) -
          ((Finset.range (x + 1)).filter Nat.Prime).card / ((q : ℝ) - 1))) /
        ((Finset.range (x + 1)).filter Nat.Prime).card)
    Filter.atTop (nhds 0)

section

/-! ### Part 1: Exact combinatorial decomposition of Fouvry primes -/

private lemma fouvry_iff (p : ℕ) :
    fouvry p = true ↔ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ p ^ 2 < q ^ 3 := by
  simp only [fouvry, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hp, q, hqmem, hlt⟩
    have hpm : p - 1 ≠ 0 := by have := hp.two_le; omega
    obtain ⟨hqp, hqdvd⟩ := (Nat.mem_primeFactorsList hpm).mp hqmem
    exact ⟨hp, q, hqp, hqdvd, hlt⟩
  · rintro ⟨hp, q, hqp, hqdvd, hlt⟩
    have hpm : p - 1 ≠ 0 := by have := hp.two_le; omega
    exact ⟨hp, q, (Nat.mem_primeFactorsList hpm).mpr ⟨hqp, hqdvd⟩, hlt⟩

private lemma unique_large_prime_factor {p q₁ q₂ : ℕ} (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hd₁ : q₁ ∣ p - 1) (hd₂ : q₂ ∣ p - 1)
    (h₁ : p ^ 2 < q₁ ^ 3) (h₂ : p ^ 2 < q₂ ^ 3) : q₁ = q₂ := by
  by_contra hne
  have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hmul : q₁ * q₂ ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hp2 : 2 ≤ p := hp.two_le
  have hle : q₁ * q₂ ≤ p - 1 := Nat.le_of_dvd (by omega) hmul
  have hlt : q₁ * q₂ < p := by omega
  have hcube : (q₁ * q₂) ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hmul_cube : (q₁ * q₂) ^ 3 = q₁ ^ 3 * q₂ ^ 3 := mul_pow q₁ q₂ 3
  have hprod : p ^ 2 * p ^ 2 < q₁ ^ 3 * q₂ ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  have hpow4 : p ^ 3 ≤ p ^ 2 * p ^ 2 := by nlinarith
  omega

private lemma prime_cube_ne_sq {q p : ℕ} (hq : q.Prime) : p ^ 2 ≠ q ^ 3 := by
  intro h
  have hf := congrArg (fun n : ℕ => n.factorization q) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hq.factorization_self, mul_one] at hf
  omega

private lemma prime_sq_lt_cube_iff {q p : ℕ} (hq : q.Prime) :
    p ^ 2 < q ^ 3 ↔ p ≤ Nat.sqrt (q ^ 3) := by
  rw [Nat.le_sqrt, ← sq]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (prime_cube_ne_sq hq)⟩

private lemma fouvry_card_eq_small_add_large (x : ℕ) :
    ((Finset.range (x + 1)).filter (fun p => fouvry p)).card =
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q ^ 3 ≤ x ^ 2),
        ((Finset.range (Nat.sqrt (q ^ 3) + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card) +
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
        ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card) := by
  have hunion :
      (Finset.range (x + 1)).filter (fun p => fouvry p) =
        ((Finset.range (x + 1)).filter Nat.Prime).biUnion
          (fun q => (Finset.range (x + 1)).filter
            (fun p => p.Prime ∧ q ∣ p - 1 ∧ p ^ 2 < q ^ 3)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, fouvry_iff]
    constructor
    · rintro ⟨hpx, hp, q, hqp, hqdvd, hlt⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hqp_le : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqdvd
      exact ⟨q, ⟨by omega, hqp⟩, hpx, hp, hqdvd, hlt⟩
    · rintro ⟨q, ⟨_, hqp⟩, hpx, hp, hqdvd, hlt⟩
      exact ⟨hpx, hp, q, hqp, hqdvd, hlt⟩
  have hdisj :
      Set.PairwiseDisjoint (↑((Finset.range (x + 1)).filter Nat.Prime) : Set ℕ)
        (fun q => (Finset.range (x + 1)).filter
          (fun p => p.Prime ∧ q ∣ p - 1 ∧ p ^ 2 < q ^ 3)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (unique_large_prime_factor hp₁.2.1 hq₁.2 hq₂.2 hp₁.2.2.1 hp₂.2.2.1
      hp₁.2.2.2 hp₂.2.2.2)
  rw [hunion, Finset.card_biUnion hdisj]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (x + 1)).filter Nat.Prime)
    (fun q => q ^ 3 ≤ x ^ 2)]
  simp only [Finset.filter_filter, not_le]
  congr 1
  · refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, prime_sq_lt_cube_iff hq.2.1]
    constructor
    · rintro ⟨_, hp, hqdvd, hle⟩
      exact ⟨by omega, hp, hqdvd⟩
    · rintro ⟨hle, hp, hqdvd⟩
      have hpsq : p ^ 2 ≤ q ^ 3 := ((prime_sq_lt_cube_iff hq.2.1).mpr (by omega)).le
      have hpx : p ≤ x := by nlinarith
      exact ⟨by omega, hp, hqdvd, by omega⟩
  · refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hpx, hp, hqdvd, _⟩
      exact ⟨hpx, hp, hqdvd⟩
    · rintro ⟨hpx, hp, hqdvd⟩
      have hpsq : p ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact ⟨hpx, hp, hqdvd, lt_of_le_of_lt hpsq hq.2.2⟩

/-! ### Part 2: Chebyshev upper bound and Mertens first theorem -/

private lemma prod_primes_Ioc_even_le (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ 4 ^ m := by
  have hdvd : ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ (2 * m).choose m := by
    refine Finset.prod_primes_dvd ((2 * m).choose m)
      (fun p hp => (Finset.mem_filter.mp hp).2.prime) fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpfac : p ∣ (2 * m).factorial := hp.2.dvd_factorial.mpr hp.1.2
    have hnotm : ¬ p ∣ m.factorial := by rw [hp.2.dvd_factorial]; omega
    have hmul : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    rw [← hmul] at hpfac
    rcases hp.2.dvd_mul.mp hpfac with h1 | h2
    · exact h1
    · rcases hp.2.dvd_mul.mp h2 with h3 | h3 <;> exact absurd h3 hnotm
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  exact (Nat.le_of_dvd hpos hdvd).trans (Nat.centralBinom_le_four_pow m)

private lemma prod_primes_Ioc_odd_le (m : ℕ) :
    ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤ 4 ^ m := by
  have hdvd :
      ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ∣ (2 * m + 1).choose m := by
    refine Finset.prod_primes_dvd ((2 * m + 1).choose m)
      (fun p hp => (Finset.mem_filter.mp hp).2.prime) fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpfac : p ∣ (2 * m + 1).factorial := hp.2.dvd_factorial.mpr hp.1.2
    have hnotm : ¬ p ∣ m.factorial := by rw [hp.2.dvd_factorial]; omega
    have hnotm1 : ¬ p ∣ (m + 1).factorial := by rw [hp.2.dvd_factorial]; omega
    have hmul :
        (2 * m + 1).choose m * (m.factorial * (m + 1).factorial) = (2 * m + 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    rw [← hmul] at hpfac
    rcases hp.2.dvd_mul.mp hpfac with h1 | h2
    · exact h1
    · rcases hp.2.dvd_mul.mp h2 with h3 | h3
      · exact absurd h3 hnotm
      · exact absurd h3 hnotm1
  have hpos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h
    exact h
  have hpair :
      (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
        ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => (2 * m + 1).choose k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have h4 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  have hcle : (2 * m + 1).choose m ≤ 4 ^ m := by omega
  exact (Nat.le_of_dvd hpos hdvd).trans hcle

private lemma sum_log_primes_Ioc_le {a b m : ℕ}
    (hprod : ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p ≤ 4 ^ m) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) ≤ (m : ℝ) * Real.log 4 := by
  have hpos : (0 : ℝ) < (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    exact Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hle_real : (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ m := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  calc
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)
        = Real.log (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)) := by
            rw [Real.log_prod]
            intro p hp
            exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    _ ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log hpos hle_real
    _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m

private lemma sum_primes_range_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.range (b + 1)).filter Nat.Prime, f p =
      (∑ p ∈ (Finset.range (a + 1)).filter Nat.Prime, f p) +
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, f p := by
  rw [← Finset.sum_union]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpb, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hpa, hp⟩ | ⟨⟨_, hpb⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
    omega

private lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : (Finset.range 1).filter Nat.Prime = ∅ := by decide
      rw [h0, Finset.sum_empty]
      simp
    | 1 =>
      have h1 : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      rw [h1, Finset.sum_empty]
      have h4 : (1 : ℝ) ≤ 4 := by norm_num
      simpa using Real.log_nonneg h4
    | k + 2 =>
      rcases Nat.even_or_odd (k + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm2 : k + 2 = 2 * m := by omega
        rw [hm2, sum_primes_range_split (show m ≤ 2 * m by omega)]
        have h1 := ih m (by omega)
        have h2 := sum_log_primes_Ioc_le (prod_primes_Ioc_even_le m)
        push_cast at h1 ⊢
        linarith
      · have hm2 : k + 2 = 2 * m + 1 := by omega
        rw [hm2, sum_primes_range_split (show m + 1 ≤ 2 * m + 1 by omega)]
        have h1 := ih (m + 1) (by omega)
        have h2 := sum_log_primes_Ioc_le (prod_primes_Ioc_odd_le m)
        push_cast at h1 ⊢
        linarith

private lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_le : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle_real : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hfac_le
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hle_real
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma le_log_factorial (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have ihk := ih hk1
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((k + 1).factorial : ℝ) =
          Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1pos.ne' hkf.ne']
      have hlog_step :
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
        have hmul := mul_le_mul_of_nonneg_left hle hkpos.le
        have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
          push_cast
          field_simp [hkpos.ne']
          ring
        linarith
      rw [hstep]
      push_cast at hlog_step ⊢
      linarith

private lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsupp : n.factorial.factorization.support = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Nat.support_factorization, Nat.mem_primeFactors, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨by have := hp.dvd_factorial.mp hdvd; omega, hp⟩
    · rintro ⟨hple, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr (by omega), hne⟩
  have hprod :
      (n.factorial : ℝ) =
        ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
          ((p : ℝ) ^ (padicValNat p n.factorial)) := by
    have hnat := Nat.prod_factorization_pow_eq_self hne
    rw [Finsupp.prod, hsupp] at hnat
    have hnat' :
        ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ^ (padicValNat p n.factorial) =
          n.factorial := by
      refine (Finset.prod_congr rfl fun p hp => ?_).trans hnat
      have hpp := (Finset.mem_filter.mp hp).2
      rw [Nat.factorization_def n.factorial hpp]
    exact_mod_cast hnat'.symm
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) _
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero)

private lemma padicValNat_factorial_lower {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlog : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  have hval := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (by omega)
  have h1mem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hge_nat : n / p ≤ padicValNat p n.factorial := by
    rw [hval]
    have hle := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
    simpa using hle
  have hdiv_lt : n < (n / p + 1) * p := by
    have hrem := Nat.div_add_mod n p
    have hmod := Nat.mod_lt n hp.pos
    nlinarith
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hdiv_real : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hppos]
    have hlt_r : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hdiv_lt
    linarith
  exact hdiv_real.trans (by exact_mod_cast hge_nat)

private lemma padicValNat_factorial_upper {p n : ℕ} (hp : p.Prime) :
    (padicValNat p n.factorial : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (by omega)
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hstep :
      (padicValNat p n.factorial : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i := by
    rw [hval, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n) (n := p ^ i))
  have hgeom :
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i ≤ 1 / ((p : ℝ) - 1) := by
    have hshift :
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range (Nat.log p n), ((1 : ℝ) / (p : ℝ)) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm 1 j, pow_succ, one_div_pow]
      ring
    rw [hshift]
    have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hppos.ne'] at h
      linarith
    rw [geom_sum_eq hne]
    have hnum : 1 - ((1 : ℝ) / (p : ℝ)) ^ (Nat.log p n) ≤ 1 := by
      have hnn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (Nat.log p n) := by positivity
      linarith
    have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hppos]; linarith
    have hquot :
        (((1 : ℝ) / (p : ℝ)) ^ (Nat.log p n) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ (Nat.log p n)) / (1 - 1 / (p : ℝ)) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [hquot]
    calc
      (1 / (p : ℝ)) * ((1 - ((1 : ℝ) / (p : ℝ)) ^ (Nat.log p n)) / (1 - 1 / (p : ℝ)))
          ≤ (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) := by gcongr
      _ = 1 / ((p : ℝ) - 1) := by field_simp [hppos.ne', hpm1.ne']
  have hmul :
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    have hrw :
        ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℝ) / (p : ℝ) ^ i =
          (n : ℝ) * ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrw]
    calc
      (n : ℝ) * ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i
          ≤ (n : ℝ) * (1 / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
      _ = (n : ℝ) / ((p : ℝ) - 1) := by ring
  have hsplit : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [hppos.ne', hpm1.ne']
    ring
  linarith

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 := by
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Ico 2 (n + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_Ico]
    exact ⟨hp.2.two_le, hp.1⟩
  have hnn : ∀ k ∈ Finset.Ico 2 (n + 1),
      0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  have hterm : ∀ k ∈ Finset.Ico 2 (n + 1),
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        6 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hkm1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
    have hsk1 : (0 : ℝ) < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hkm1pos
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
      have h1 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [← hsq, Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos hsk
      linarith
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) - 1) := by
      have hsq1 : (Real.sqrt (k : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((k : ℝ) - 1)) ^ 2 := by
        rw [Real.sq_sqrt hkpos.le, mul_pow, Real.sq_sqrt hkm1pos.le]
        linarith
      nlinarith only [hsq1, hsk, hsk1]
    have hdiff_id :
        1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
      have hsum_pos : (0 : ℝ) < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by linarith
      field_simp [hsk.ne', hsk1.ne', hsum_pos.ne']
      have h1 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
      have h2 : (Real.sqrt ((k : ℝ) - 1)) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hkm1pos.le
      nlinarith only [h1, h2]
    have hden_le :
        Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤
          3 * (((k : ℝ) - 1) * Real.sqrt (k : ℝ)) := by
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 3 * Real.sqrt ((k : ℝ) - 1) := by
        linarith
      have h2 : (Real.sqrt ((k : ℝ) - 1)) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hkm1pos.le
      nlinarith only [mul_le_mul_of_nonneg_left hsum_le (mul_pos hsk1 hsk).le, h2, hsk]
    have hden_pos :
        0 < Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) := by positivity
    have hinv :
        1 / (3 * (((k : ℝ) - 1) * Real.sqrt (k : ℝ))) ≤
          1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) :=
      one_div_le_one_div_of_le hden_pos hden_le
    have hmid_eq :
        (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) =
          6 * (1 / (3 * (((k : ℝ) - 1) * Real.sqrt (k : ℝ)))) := by
      have hsq_k : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkpos.le
      field_simp [hkpos.ne', hkm1pos.ne', hsk.ne']
      nlinarith only [hsq_k]
    calc
      Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
          ≤ (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 6 * (1 / (3 * (((k : ℝ) - 1) * Real.sqrt (k : ℝ)))) := hmid_eq
      _ ≤ 6 * (1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)))) := by linarith
      _ = 6 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by rw [← hdiff_id]
  have htele : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Ico 2 (m + 1),
        (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) = 1 - 1 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; simp
      · have hr1 : 1 ≤ r := by omega
        rw [Finset.sum_Ico_succ_top (by omega), ih hr1]
        push_cast
        ring
  calc
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Ico 2 (n + 1), Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
    _ ≤ ∑ k ∈ Finset.Ico 2 (n + 1),
          6 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 6 * ∑ k ∈ Finset.Ico 2 (n + 1),
          (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 6 := by
          by_cases hn : 1 ≤ n
          · rw [htele n hn]
            have hnn2 : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
            linarith
          · have hn0 : n = 0 := by omega
            subst hn0
            norm_num

private lemma mertens_first (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
      Real.log (n : ℝ)| ≤ 7 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogfac := log_factorial_eq_sum_padicValNat n
  have hupper_sum :
      (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        Real.log (n.factorial : ℝ) := by
    rw [hlogfac, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpmem : p < n + 1 ∧ p.Prime := by
      simpa only [Finset.mem_filter, Finset.mem_range] using hp
    have hlow := padicValNat_factorial_lower hpmem.2 (Nat.lt_succ_iff.mp hpmem.1)
    have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpmem.2.one_lt.le)
    have hmul := mul_le_mul_of_nonneg_right hlow hlognn
    have hlhs :
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
    linarith
  have hlower_sum :
      Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [hlogfac, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpmem : p < n + 1 ∧ p.Prime := by
      simpa only [Finset.mem_filter, Finset.mem_range] using hp
    have hup := padicValNat_factorial_upper (n := n) hpmem.2
    have hlognn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpmem.2.one_lt.le)
    have hmul := mul_le_mul_of_nonneg_right hup hlognn
    have hrhs :
        ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    linarith
  have htheta := chebyshev_theta_le n
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hfac_up := log_factorial_le n
  have hfac_low := le_log_factorial n hn
  have herr := sum_log_div_mul_pred_le n
  have htheta7 :
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * 7 :=
    htheta.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog4]) hnpos.le)
  have herr6 :
      (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (n : ℝ) * 6 :=
    mul_le_mul_of_nonneg_left herr hnpos.le
  have hup_n :
      (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
        Real.log (n : ℝ)) ≤ (n : ℝ) * 7 := by
    rw [mul_sub]
    linarith only [hupper_sum, htheta7, hfac_up]
  have hlow_n :
      (n : ℝ) * (-7) ≤
        (n : ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
          Real.log (n : ℝ)) := by
    rw [mul_sub]
    linarith only [hlower_sum, herr6, hfac_low]
  rw [abs_le]
  exact ⟨le_of_mul_le_mul_left hlow_n hnpos, le_of_mul_le_mul_left hup_n hnpos⟩

/-! ### Part 3: Discrete Abel summation and Mertens' second theorem on `(x^(2/3), x]` -/

private lemma abel_sum_Ioc (f g : ℕ → ℝ) (y x : ℕ) (hyx : y < x) :
    ∑ n ∈ Finset.Ioc y x, (f n - f (n - 1)) * g n =
      f x * g x - f y * g (y + 1) +
        ∑ n ∈ Finset.Ico (y + 1) x, f n * (g n - g (n + 1)) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = y
    · subst hk
      have h1 : Finset.Ioc k (k + 1) = {k + 1} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ico (k + 1) (k + 1) = ∅ := Finset.Ico_self _
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, Nat.add_sub_cancel]
      ring
    · have hyk : y < k := by omega
      have hsplit : Finset.Ioc y (k + 1) = insert (k + 1) (Finset.Ioc y k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hyk, Finset.sum_Ico_succ_top (by omega),
        Nat.add_sub_cancel]
      ring

private lemma sum_inv_mul_pred_Ioc (y x : ℕ) (hy : 1 ≤ y) (hyx : y ≤ x) :
    ∑ n ∈ Finset.Ioc y x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 / (y : ℝ) - 1 / (x : ℝ) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < y
    · have hky : k + 1 = y := by omega
      rw [hky, Finset.Ioc_self, Finset.sum_empty, sub_self]
    · have hyk : y ≤ k := by omega
      have hsplit : Finset.Ioc y (k + 1) = insert (k + 1) (Finset.Ioc y k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hyk]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp [hkpos.ne', hk1pos.ne']
      ring

private lemma one_le_log_of_four_le (n : ℕ) (hn : 4 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp] at hlog
  exact hlog.le

private lemma log_succ_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hn1pos.ne' hnpos.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
  have hr : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
    push_cast
    field_simp [hnpos.ne']
    ring
  linarith

private lemma sum_inv_pred_sub_inv_le (y x : ℕ) (hy : 3 ≤ y) (hyx : y < x) :
    |(∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
      (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / (q : ℝ))| ≤ 1 / (y : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  have heq :
      ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, ((1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
        ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    field_simp [hqpos.ne', hqm1.ne']
    ring
  rw [heq, abs_of_nonneg]
  · calc
      ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
          ≤ ∑ n ∈ Finset.Ioc y x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro n hn _
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
                have := (Finset.mem_Ioc.mp hn).1
                exact_mod_cast (show 2 ≤ n by omega)
              have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
              positivity
      _ = 1 / (y : ℝ) - 1 / (x : ℝ) := sum_inv_mul_pred_Ioc y x (by omega) (by omega)
      _ ≤ 1 / (y : ℝ) := by
              have hxnn : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
              linarith
  · refine Finset.sum_nonneg fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity

private lemma mertens_bdry_le (y x : ℕ) (hy : 3 ≤ y) (hyx : y < x) :
    |(∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
        (1 / Real.log (x : ℝ)) -
      (∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) *
        (1 / Real.log ((y + 1 : ℕ) : ℝ))| ≤
      1 / (y : ℝ) + 14 / Real.log ((y + 1 : ℕ) : ℝ) := by
  set Sx := ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  set Sy := ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hlog_y1_ge1 : (1 : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
    one_le_log_of_four_le (y + 1) (by omega)
  have hlog_x_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := one_le_log_of_four_le x (by omega)
  have hlog_y1_le_x : Real.log ((y + 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hyx)
  have hlog_y_le_y1 : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega))
      (by exact_mod_cast (show y ≤ y + 1 by omega))
  have hsplit :
      Sx * (1 / Real.log (x : ℝ)) - Sy * (1 / Real.log ((y + 1 : ℕ) : ℝ)) =
        (Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ) +
          (Sx - Real.log (x : ℝ)) / Real.log (x : ℝ) -
          (Sy - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ) := by
    field_simp [(show (0 : ℝ) < Real.log (x : ℝ) by linarith).ne',
      (show (0 : ℝ) < Real.log ((y + 1 : ℕ) : ℝ) by linarith).ne']
    ring
  rw [hsplit]
  have h1 :
      |(Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ)| ≤
        1 / (y : ℝ) := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    calc
      (Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ)
          ≤ (1 / (y : ℝ)) / 1 :=
              div_le_div₀ (by positivity) (log_succ_sub_log_le y (by omega)) (by norm_num) hlog_y1_ge1
      _ = 1 / (y : ℝ) := div_one _
  have h2 : |(Sx - Real.log (x : ℝ)) / Real.log (x : ℝ)| ≤ 7 / Real.log ((y + 1 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < Real.log (x : ℝ) by linarith)]
    calc
      |Sx - Real.log (x : ℝ)| / Real.log (x : ℝ)
          ≤ 7 / Real.log (x : ℝ) :=
              div_le_div_of_nonneg_right (mertens_first x (by omega)) (by linarith)
      _ ≤ 7 / Real.log ((y + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_y1_le_x
  have h3 :
      |(Sy - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ)| ≤
        7 / Real.log ((y + 1 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < Real.log ((y + 1 : ℕ) : ℝ) by linarith)]
    exact div_le_div_of_nonneg_right (mertens_first y (by omega)) (by linarith)
  have htri1 := abs_sub
    ((Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ) +
      (Sx - Real.log (x : ℝ)) / Real.log (x : ℝ))
    ((Sy - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ))
  have htri2 := abs_add_le
    ((Real.log ((y + 1 : ℕ) : ℝ) - Real.log (y : ℝ)) / Real.log ((y + 1 : ℕ) : ℝ))
    ((Sx - Real.log (x : ℝ)) / Real.log (x : ℝ))
  have h14 :
      7 / Real.log ((y + 1 : ℕ) : ℝ) + 7 / Real.log ((y + 1 : ℕ) : ℝ) =
        14 / Real.log ((y + 1 : ℕ) : ℝ) := by ring
  linarith

private lemma sum_Ico_sub_tele (h : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (h n - h (n + 1)) = h a - h b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ k ih =>
    by_cases hka : k < a
    · have hak : a = k + 1 := by omega
      subst hak
      simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      ring

private lemma mertens_err_sum_le (y x : ℕ) (hy : 3 ≤ y) (hyx : y < x) :
    |∑ n ∈ Finset.Ico (y + 1) x,
        ((∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          Real.log (n : ℝ)) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      7 / Real.log ((y + 1 : ℕ) : ℝ) := by
  have htele := sum_Ico_sub_tele (fun n => 1 / Real.log (n : ℝ)) (y + 1) x (by omega)
  calc
    |∑ n ∈ Finset.Ico (y + 1) x,
        ((∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          Real.log (n : ℝ)) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Ico (y + 1) x,
            |((∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
              Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico (y + 1) x,
          7 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Ico] at hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hln : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_four_le n (by omega)
          have hln1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log hnpos (by exact_mod_cast (show n ≤ n + 1 by omega))
          have hdiffnn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le (by linarith) hln1
          rw [abs_mul, abs_of_nonneg hdiffnn]
          exact mul_le_mul_of_nonneg_right (mertens_first n (by omega)) hdiffnn
    _ = 7 * (1 / Real.log ((y + 1 : ℕ) : ℝ) - 1 / Real.log (x : ℝ)) := by
          rw [← Finset.mul_sum, htele]
    _ ≤ 7 / Real.log ((y + 1 : ℕ) : ℝ) := by
          have hlogx : (1 : ℝ) ≤ Real.log (x : ℝ) := one_le_log_of_four_le x (by omega)
          have hxnn : (0 : ℝ) ≤ 1 / Real.log (x : ℝ) := by positivity
          have h7 :
              7 * (1 / Real.log ((y + 1 : ℕ) : ℝ)) = 7 / Real.log ((y + 1 : ℕ) : ℝ) := by ring
          linarith

private lemma mertens_main_sum_le (y x : ℕ) (hy : 3 ≤ y) (hyx : y < x) :
    |(∑ n ∈ Finset.Ico (y + 1) x,
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
      (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)))| ≤ 1 / (y : ℝ) := by
  have htele_log :
      ∑ n ∈ Finset.Ico (y + 1) x,
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)) := by
    have h := sum_Ico_sub_tele (fun n => -Real.log (Real.log (n : ℝ))) (y + 1) x (by omega)
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h
  rw [← htele_log, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Ico (y + 1) x,
      |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
        1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    have hn4 : 4 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_four_le n hn4
    have hab : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hnpos (by exact_mod_cast (show n ≤ n + 1 by omega))
    have ha_pos : (0 : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) := by linarith
    have hb_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
    have hterm_eq :
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hb_pos.ne', ha_pos.ne']
    rw [hterm_eq]
    have hlow :
        1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h
      linarith
    have hup :
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
          Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h
      linarith
    have hdiff_id :
        (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
          (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ^ 2 /
            (Real.log ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      field_simp [hb_pos.ne', ha_pos.ne']
    have hdiff_le := log_succ_sub_log_le n (by omega)
    have hsq_le :
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ^ 2 /
          (Real.log ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
          1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hab_prod : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        nlinarith only [hb1, hab]
      have hsq_num :
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
        nlinarith only [hab, hdiff_le]
      have h1 :
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ^ 2 /
            (Real.log ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤ (1 / (n : ℝ)) ^ 2 := by
        calc
          _ ≤ (1 / (n : ℝ)) ^ 2 / 1 :=
              div_le_div₀ (by positivity) hsq_num (by norm_num) hab_prod
          _ = (1 / (n : ℝ)) ^ 2 := div_one _
      have h2 : (1 / (n : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [one_div_pow]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have hnm1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith only [hn2]
        exact one_div_le_one_div_of_le hnm1 (by nlinarith only [hn2])
      linarith
    rw [abs_le]
    constructor <;> linarith
  calc
    |∑ n ∈ Finset.Ico (y + 1) x,
        (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
        ≤ ∑ n ∈ Finset.Ico (y + 1) x,
            |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico (y + 1) x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Ioc y x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro n hn
            simp only [Finset.mem_Ico] at hn
            simp only [Finset.mem_Ioc]
            omega
          · intro n hn _
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
              have := (Finset.mem_Ioc.mp hn).1
              exact_mod_cast (show 2 ≤ n by omega)
            have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            positivity
    _ = 1 / (y : ℝ) - 1 / (x : ℝ) := sum_inv_mul_pred_Ioc y x (by omega) (by omega)
    _ ≤ 1 / (y : ℝ) := by
          have hxnn : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
          linarith

private lemma mertens_window_approx (y x : ℕ) (hy : 3 ≤ y) (hyx : y < x) :
    |(∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
      (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)))| ≤
      3 / (y : ℝ) + 21 / Real.log ((y + 1 : ℕ) : ℝ) := by
  let S : ℕ → ℝ := fun n =>
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hS_step : ∀ n : ℕ, 1 ≤ n →
      S n - S (n - 1) = if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    dsimp only [S]
    rw [Nat.add_sub_cancel, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp)]
      ring
    · ring
  have hsum_prime_eq :
      ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / (q : ℝ) =
        ∑ n ∈ Finset.Ioc y x, (S n - S (n - 1)) * (1 / Real.log (n : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn4 : 4 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [hS_step n (by omega)]
    split_ifs with hp
    · have hlogpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_le_log_of_four_le n hn4]
      field_simp [hlogpos.ne']
    · simp
  have habel := abel_sum_Ioc S (fun n => 1 / Real.log (n : ℝ)) y x hyx
  have hsum_decomp :
      ∑ n ∈ Finset.Ico (y + 1) x,
          S n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.Ico (y + 1) x,
          (S n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Finset.Ico (y + 1) x,
          Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  set A := (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
    (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / (q : ℝ))
  set B := S x * (1 / Real.log (x : ℝ)) - S y * (1 / Real.log ((y + 1 : ℕ) : ℝ))
  set C := ∑ n ∈ Finset.Ico (y + 1) x,
    (S n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
  set D := (∑ n ∈ Finset.Ico (y + 1) x,
      Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
    (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)))
  have htotal :
      (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
        (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) =
        A + B + C + D := by
    dsimp only [A, B, C, D]
    rw [hsum_prime_eq, habel, hsum_decomp]
    ring
  rw [htotal]
  have hA : |A| ≤ 1 / (y : ℝ) := sum_inv_pred_sub_inv_le y x hy hyx
  have hB : |B| ≤ 1 / (y : ℝ) + 14 / Real.log ((y + 1 : ℕ) : ℝ) := mertens_bdry_le y x hy hyx
  have hC : |C| ≤ 7 / Real.log ((y + 1 : ℕ) : ℝ) := mertens_err_sum_le y x hy hyx
  have hD : |D| ≤ 1 / (y : ℝ) := mertens_main_sum_le y x hy hyx
  have h1 := abs_add_le (A + B + C) D
  have h2 := abs_add_le (A + B) C
  have h3 := abs_add_le A B
  have hcomb :
      1 / (y : ℝ) + (1 / (y : ℝ) + 14 / Real.log ((y + 1 : ℕ) : ℝ)) +
        7 / Real.log ((y + 1 : ℕ) : ℝ) + 1 / (y : ℝ) =
        3 / (y : ℝ) + 21 / Real.log ((y + 1 : ℕ) : ℝ) := by ring
  linarith

private lemma mertens_fouvry_window :
    Filter.Tendsto
      (fun x : ℕ =>
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
          (1 : ℝ) / ((q : ℝ) - 1))
      Filter.atTop (nhds (Real.log (3 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 3 ≤ M ∧ 25 / Real.log ((M + 1 : ℕ) : ℝ) < ε / 2 := by
    have htend : Filter.Tendsto (fun m : ℕ => 25 / Real.log ((m + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop h1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε / 2) (by linarith)
    refine ⟨max N 3, le_max_right _ _, ?_⟩
    have h := hN (max N 3) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · have hlog : (1 : ℝ) ≤ Real.log ((max N 3 + 1 : ℕ) : ℝ) :=
        one_le_log_of_four_le _ (by omega)
      positivity
  have hcont : ContinuousAt Real.log (3 / 2 : ℝ) :=
    Real.continuousAt_log (by norm_num)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hlog_close⟩ := hcont (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 ≤ K ∧ 3 / ((K : ℝ) * Real.log ((K + 1 : ℕ) : ℝ)) < δ := by
    have htend : Filter.Tendsto (fun k : ℕ => 3 / ((k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
          (Real.tendsto_log_atTop.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      exact tendsto_const_nhds.div_atTop h1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend δ hδ
    refine ⟨max N 3, le_max_right _ _, ?_⟩
    have h := hN (max N 3) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · have hlog : (1 : ℝ) ≤ Real.log ((max N 3 + 1 : ℕ) : ℝ) :=
        one_le_log_of_four_le _ (by omega)
      positivity
  let B := max M K
  refine ⟨(B + 1) ^ 2 + 8, fun x hx => ?_⟩
  have hx8 : 8 ≤ x := by omega
  have hex : ∃ k : ℕ, x ^ 2 < (k + 1) ^ 3 := by
    refine ⟨x, ?_⟩
    have hcube : (x + 1) ^ 3 = x ^ 3 + 3 * x ^ 2 + 3 * x + 1 := by ring
    omega
  set y := Nat.find hex with hy_def
  have hy_spec : x ^ 2 < (y + 1) ^ 3 := Nat.find_spec hex
  have hy_le : y ^ 3 ≤ x ^ 2 := by
    cases hyeq : y with
    | zero => simp
    | succ r =>
      have hmin : ¬ (x ^ 2 < (r + 1) ^ 3) :=
        Nat.find_min hex (show r < Nat.find hex by omega)
      exact le_of_not_gt hmin
  have hy_ge_B : B ≤ y := by
    by_contra hlt
    have hyB : y + 1 ≤ B := by omega
    have h1 : (y + 1) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hyB 3
    have h2 : B ^ 3 ≤ x ^ 2 := by
      have hB : (B + 1) ^ 2 ≤ x := by omega
      have hBpos : 0 < B := by omega
      calc
        B ^ 3 ≤ B ^ 3 * B := Nat.le_mul_of_pos_right _ hBpos
        _ = (B ^ 2) ^ 2 := by ring
        _ ≤ ((B + 1) ^ 2) ^ 2 :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ B) 2) 2
        _ ≤ x ^ 2 := Nat.pow_le_pow_left hB 2
    omega
  have hy3 : 3 ≤ y := by omega
  have hyM : M ≤ y := le_trans (le_max_left _ _) hy_ge_B
  have hyK : K ≤ y := le_trans (le_max_right _ _) hy_ge_B
  have hyx : y < x := by
    by_contra hge
    have hxy : x ≤ y := by omega
    have h1 : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hxy 3
    nlinarith only [h1, hx8, hy_le]
  have hfilt :
      (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3) =
        (Finset.Ioc y x).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hqx, hqp, hq3⟩
      refine ⟨⟨?_, by omega⟩, hqp⟩
      by_contra hle
      have hqy : q ≤ y := by omega
      have h1 : q ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hqy 3
      omega
    · rintro ⟨⟨hyq, hqx⟩, hqp⟩
      refine ⟨by omega, hqp, ?_⟩
      have h1 : (y + 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  rw [hfilt, Real.dist_eq]
  have happrox := mertens_window_approx y x hy3 hyx
  have hlog_y1_ge1 : (1 : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
    one_le_log_of_four_le (y + 1) (by omega)
  have hlog_x_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := one_le_log_of_four_le x (by omega)
  have hlog_y1_le_y : Real.log ((y + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((y + 1 : ℕ) : ℝ) by positivity)
    have hcast : ((y + 1 : ℕ) : ℝ) - 1 = (y : ℝ) := by push_cast; ring
    linarith
  have herr_small : 3 / (y : ℝ) + 21 / Real.log ((y + 1 : ℕ) : ℝ) < ε / 2 := by
    have h1 : 3 / (y : ℝ) ≤ 3 / Real.log ((y + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_y1_le_y
    have h2 :
        Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show M + 1 ≤ y + 1 by omega))
    have h3 :
        25 / Real.log ((y + 1 : ℕ) : ℝ) ≤ 25 / Real.log ((M + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num)
        (by linarith [one_le_log_of_four_le (M + 1) (by omega)]) h2
    have h24 :
        3 / Real.log ((y + 1 : ℕ) : ℝ) + 21 / Real.log ((y + 1 : ℕ) : ℝ) ≤
          25 / Real.log ((y + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < Real.log ((y + 1 : ℕ) : ℝ) := by linarith
      have hr :
          25 / Real.log ((y + 1 : ℕ) : ℝ) -
            (3 / Real.log ((y + 1 : ℕ) : ℝ) + 21 / Real.log ((y + 1 : ℕ) : ℝ)) =
            1 / Real.log ((y + 1 : ℕ) : ℝ) := by ring
      have hnn : (0 : ℝ) ≤ 1 / Real.log ((y + 1 : ℕ) : ℝ) := by positivity
      linarith
    linarith
  have hratio_close : |Real.log (x : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) - 3 / 2| < δ := by
    have hypos : (0 : ℝ) < (y : ℝ) := by positivity
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    have hup_log : 2 * Real.log (x : ℝ) ≤ 3 * Real.log ((y + 1 : ℕ) : ℝ) := by
      have hcast : ((x : ℝ) ^ 2) < (((y + 1 : ℕ) : ℝ) ^ 3) := by exact_mod_cast hy_spec
      have h := Real.log_lt_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at h
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h2, h3] at h
      linarith
    have hlow_log : 3 * Real.log (y : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      have hcast : ((y : ℝ) ^ 3) ≤ ((x : ℝ) ^ 2) := by exact_mod_cast hy_le
      have h := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at h
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h2, h3] at h
      linarith
    have hstep_y := log_succ_sub_log_le y (by omega)
    have hdiff_up : Real.log (x : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hdiff_low :
        3 / 2 - 3 / (2 * (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) ≤
          Real.log (x : ℝ) / Real.log ((y + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hmul :
          (3 / 2 - 3 / (2 * (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ))) *
            Real.log ((y + 1 : ℕ) : ℝ) =
            (3 / 2) * Real.log ((y + 1 : ℕ) : ℝ) - (3 / 2) * (1 / (y : ℝ)) := by
        field_simp [hypos.ne', (show (0 : ℝ) < Real.log ((y + 1 : ℕ) : ℝ) by linarith).ne']
      rw [hmul]
      linarith
    have hbound_K :
        3 / (2 * (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) < δ := by
      have h1 :
          (K : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
            (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) := by
        have hK1 : (K : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyK
        have hK2 : Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show K + 1 ≤ y + 1 by omega))
        have hK3 : (0 : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
          linarith [one_le_log_of_four_le (K + 1) (by omega)]
        exact mul_le_mul hK1 hK2 hK3 (by positivity)
      have h2 :
          3 / (2 * (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) ≤
            3 / ((y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hpos : (0 : ℝ) < (y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ) := by positivity
        linarith
      have h3 :
          3 / ((y : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)) ≤
            3 / ((K : ℝ) * Real.log ((K + 1 : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num)
        · have hKl : (1 : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
            one_le_log_of_four_le (K + 1) (by omega)
          have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
          positivity
        · exact h1
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have hlog_main :
      |(Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) -
        Real.log (3 / 2)| < ε / 2 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    simpa [Real.dist_eq] using hlog_close hratio_close
  have htri := abs_add_le
    ((∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
      (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))))
    ((Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) - Real.log (3 / 2))
  have hsum_id :
      ((∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) -
        (Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ)))) +
      ((Real.log (Real.log (x : ℝ)) - Real.log (Real.log ((y + 1 : ℕ) : ℝ))) - Real.log (3 / 2)) =
      (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)) - Real.log (3 / 2) := by
    ring
  rw [hsum_id] at htri
  linarith

/-! ### Part 4: Final assembly -/

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016578.main := by
  intro h1 h2
  have hsum :
      Filter.Tendsto
        (fun x : ℕ =>
          (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q ^ 3 ≤ x ^ 2),
            (((Finset.range (Nat.sqrt (q ^ 3) + 1)).filter
              (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ)) /
            ((Finset.range (x + 1)).filter Nat.Prime).card +
          (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
            ((((Finset.range (x + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ) -
              ((Finset.range (x + 1)).filter Nat.Prime).card / ((q : ℝ) - 1))) /
            ((Finset.range (x + 1)).filter Nat.Prime).card +
          ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
            (1 : ℝ) / ((q : ℝ) - 1))
        Filter.atTop (nhds (0 + 0 + Real.log (3 / 2))) :=
    (h1.add h2).add mertens_fouvry_window
  simp only [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with x hx
  have hpi_pos : (0 : ℝ) < (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, ?_⟩)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hpi_ne : (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≠ 0 := hpi_pos.ne'
  have hcard :
      (((Finset.range (x + 1)).filter (fun p => fouvry p)).card : ℝ) =
        (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q ^ 3 ≤ x ^ 2),
          (((Finset.range (Nat.sqrt (q ^ 3) + 1)).filter
            (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ)) +
        (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
          (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ q ∣ p - 1)).card : ℝ)) := by
    exact_mod_cast fouvry_card_eq_small_add_large x
  rw [hcard, Finset.sum_sub_distrib, sub_div]
  have hcancel :
      (∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
        (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) / ((q : ℝ) - 1)) /
          (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) =
      ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ x ^ 2 < q ^ 3),
        (1 : ℝ) / ((q : ℝ) - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp [hpi_ne]
  rw [hcancel]
  ring

end

end OMA.R_oeis_a016578_R1
