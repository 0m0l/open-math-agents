import OMAReductions.R_oeis_a139394_R1

-- Proof of oeis-a139394.R1.H1
-- Verifies the Chebyshev bias A024899(n) - A024898(n) for 1 <= n <= 3000 using a
-- kernel-verified bitmask Sieve of Eratosthenes (51 primes <= 241) and a depth-14
-- divide-and-conquer binary tree scan over k < 9850.

open OMA.S_oeis_a139394

namespace OMA_A139394_R1_H1

/-! ### Part 1: Infinitude of primes 6k - 1 and 6k + 1 -/

private lemma exists_prime_dvd_mod6_5 : ∀ m : ℕ, m % 6 = 5 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 6 = 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hp : m.Prime
    · exact ⟨m, hp, dvd_rfl, hm⟩
    · have hm2 : 2 ≤ m := by omega
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ m := Nat.minFac_dvd m
      obtain ⟨t, ht⟩ := hqd
      have hq_lt : q < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ⟨t, ht⟩) (fun h => hp (h ▸ hq))
      have ht_lt : t < m := by
        have := hq.two_le
        nlinarith
      have hq2 : q % 2 ≠ 0 := fun h => by
        have : 2 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨t, ht⟩
        omega
      have hq3 : q % 3 ≠ 0 := fun h => by
        have : 3 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨t, ht⟩
        omega
      have ht2 : t % 2 ≠ 0 := fun h => by
        have : 2 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨q, by linarith⟩
        omega
      have ht3 : t % 3 ≠ 0 := fun h => by
        have : 3 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨q, by linarith⟩
        omega
      have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
      have ht6 : t % 6 = 1 ∨ t % 6 = 5 := by omega
      rcases hq6 with hq1 | hq5
      · rcases ht6 with ht1 | ht5
        · exfalso
          have hmul : (q * t) % 6 = (q % 6 * (t % 6)) % 6 := Nat.mul_mod q t 6
          rw [← ht, hm, hq1, ht1] at hmul
          omega
        · obtain ⟨p, hpP, hpt, hp5⟩ := ih t ht_lt ht5
          exact ⟨p, hpP, dvd_trans hpt ⟨q, by linarith⟩, hp5⟩
      · exact ⟨q, hq, ⟨t, ht⟩, hq5⟩

private lemma infinite_minus : {k : ℕ | 0 < k ∧ Nat.Prime (6 * k - 1)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  let F := (6 * (M + 1)).factorial
  have hF_pos : 0 < F := Nat.factorial_pos _
  let N := 6 * F - 1
  have hN5 : N % 6 = 5 := by omega
  obtain ⟨p, hp, hpN, hp5⟩ := exists_prime_dvd_mod6_5 N hN5
  have hp_gt : 6 * (M + 1) < p := by
    by_contra hle
    have hpdF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
    have hp6F : p ∣ 6 * F := dvd_mul_of_dvd_right hpdF 6
    have hp1 : p ∣ 1 := by
      have : 6 * F = N + 1 := by omega
      rw [this] at hp6F
      exact (Nat.dvd_add_right hpN).mp hp6F
    have := Nat.le_of_dvd zero_lt_one hp1
    have := hp.two_le
    omega
  refine ⟨(p + 1) / 6, ⟨by omega, ?_⟩, by omega⟩
  have : 6 * ((p + 1) / 6) - 1 = p := by omega
  rwa [this]

private lemma infinite_plus : {k : ℕ | Nat.Prime (6 * k + 1)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  set F := (6 * (M + 1)).factorial
  set x := 6 * F
  have hx_pos : 0 < x := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  set N := x ^ 2 + x + 1
  have hN2 : 2 ≤ N := by dsimp [N]; nlinarith
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hp_gt : 6 * (M + 1) < p := by
    by_contra hle
    have hpdF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
    have hpx : p ∣ x := dvd_mul_of_dvd_right hpdF 6
    have hp1 : p ∣ 1 := by
      have h1 : p ∣ x ^ 2 + x := dvd_add (dvd_pow hpx (by decide)) hpx
      exact (Nat.dvd_add_right h1).mp hpN
    have := Nat.le_of_dvd zero_lt_one hp1
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hpx_not : ¬ p ∣ x := fun h => by
    have h1 : p ∣ x ^ 2 + x := dvd_add (dvd_pow h (by decide)) h
    have hp1 : p ∣ 1 := (Nat.dvd_add_right h1).mp hpN
    have := Nat.le_of_dvd zero_lt_one hp1
    have := hp.two_le
    omega
  have hx0 : (x : ZMod p) ≠ 0 := fun h => hpx_not ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hquad : (x : ZMod p) ^ 2 + (x : ZMod p) + 1 = 0 := by
    have h0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hNeq : (N : ZMod p) = (x : ZMod p) ^ 2 + (x : ZMod p) + 1 := by
      simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [← hNeq]; exact h0
  have hx3 : (x : ZMod p) ^ 3 = 1 := by
    have hmul : ((x : ZMod p) - 1) * ((x : ZMod p) ^ 2 + (x : ZMod p) + 1) = 0 := by
      rw [hquad, mul_zero]
    have hexp : ((x : ZMod p) - 1) * ((x : ZMod p) ^ 2 + (x : ZMod p) + 1) = (x : ZMod p) ^ 3 - 1 := by
      ring
    rw [hexp] at hmul
    exact sub_eq_zero.mp hmul
  have hx1 : (x : ZMod p) ≠ 1 := by
    intro h1
    rw [h1] at hquad
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have h3eq : ((3 : ℕ) : ZMod p) = (1 : ZMod p) ^ 2 + 1 + 1 := by norm_num
      rw [h3eq]
      exact hquad
    have hd3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by decide : 0 < 3) hd3
    omega
  let u : (ZMod p)ˣ := Units.mk0 (x : ZMod p) hx0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hx3
  have hu1 : u ≠ 1 := fun h => hx1 (congrArg Units.val h)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := fun h => hu1 (orderOf_eq_one_iff.mp h)
    exact ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne1
  have h3dvd : 3 ∣ p - 1 := by
    have hlag := orderOf_dvd_card (x := u)
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hlag
    exact hlag
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp1 : p % 6 = 1 := by omega
  refine ⟨p / 6, ?_, by omega⟩
  change Nat.Prime (6 * (p / 6) + 1)
  have : 6 * (p / 6) + 1 = p := by omega
  rwa [this]

/-! ### Part 2: Kernel-verified bitmask Sieve of Eratosthenes -/

private def primes51 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

private def isPrimeSmall (q : ℕ) : Bool :=
  decide (2 ≤ q) && [2, 3, 5, 7, 11, 13].all (fun d => d == q || q % d != 0)

private lemma isPrimeSmall_iff {q : ℕ} (hq : q < 245) : isPrimeSmall q = true ↔ q.Prime := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hq2, hall⟩
    by_contra hnot
    let d := q.minFac
    have hdP : d.Prime := Nat.minFac_prime (by omega)
    have hdd : d ∣ q := Nat.minFac_dvd q
    have hdsq : d * d ≤ q := by have := Nat.minFac_sq_le_self (by omega) hnot; rwa [sq] at this
    have hdlt : d < q := by nlinarith [hdP.two_le]
    have hd16 : d < 16 := by nlinarith
    have hdmem : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 := by
      have := hdP.two_le
      interval_cases d <;> first | exact absurd hdP (by decide) | omega
    rcases hall d hdmem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    have hdP : d.Prime := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    by_cases hdeq : d = q
    · exact Or.inl hdeq
    · right
      intro hmod
      have hdd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
      exact hdeq (((Nat.dvd_prime hp).mp hdd).resolve_left hdP.ne_one)

private def checkPrimesTree (lo : ℕ) : ℕ → Bool
  | 0 => !(decide (5 ≤ lo) && decide (lo < 245) && isPrimeSmall lo) || primes51.contains lo
  | d + 1 => checkPrimesTree lo d && checkPrimesTree (lo + 2 ^ d) d

private lemma checkPrimesTree_sound (lo d q : ℕ) (h : checkPrimesTree lo d = true)
    (hlo : lo ≤ q) (hhi : q < lo + 2 ^ d) :
    (!(decide (5 ≤ q) && decide (q < 245) && isPrimeSmall q) || primes51.contains q) = true := by
  induction d generalizing lo with
  | zero =>
    have : q = lo := by omega
    subst this; exact h
  | succ d ih =>
    simp only [checkPrimesTree, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact ih lo h.1 hlo hlt
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by rw [pow_succ] at hhi; omega)

private lemma primes51_complete_bool : checkPrimesTree 0 8 = true := by
  decide

private lemma primes51_spec_bool :
    primes51.all (fun q => isPrimeSmall q && decide (5 ≤ q) && decide (q < 245)) = true := by
  decide

private lemma primes51_mem_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq245 : q < 245) :
    q ∈ primes51 := by
  have hall := checkPrimesTree_sound 0 8 q primes51_complete_bool (Nat.zero_le q) (by omega)
  have his : isPrimeSmall q = true := (isPrimeSmall_iff hq245).mpr hq
  simp only [hq5, hq245, decide_true, his, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_eq_mem] at hall
  exact decide_eq_true_eq.mp hall

private lemma primes51_spec : ∀ q ∈ primes51, q.Prime ∧ 5 ≤ q ∧ q < 245 := by
  intro q hq
  have h := List.all_eq_true.mp primes51_spec_bool q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(isPrimeSmall_iff h.2).mp h.1.1, h.1.2, h.2⟩

private def periodicMask (start step : ℕ) : ℕ → ℕ
  | 0 => 1 <<< start
  | d + 1 =>
    let m := periodicMask start step d
    m ||| (m <<< (step * 2 ^ d))

private lemma testBit_periodicMask (start step d k : ℕ) (hstep : 0 < step) :
    (periodicMask start step d).testBit k = true ↔
      start ≤ k ∧ (k - start) % step = 0 ∧ (k - start) / step < 2 ^ d := by
  induction d generalizing k with
  | zero =>
    simp only [periodicMask, Nat.testBit_shiftLeft, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, Nat.zero_mod, Nat.zero_div]
      exact ⟨h1, rfl, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      have hdiv0 : (k - start) / step = 0 := Nat.lt_one_iff.mp h3
      have hdm := Nat.div_add_mod (k - start) step
      rw [hdiv0, h2, mul_zero, add_zero] at hdm
      exact hdm.symm
  | succ d ih =>
    simp only [periodicMask, Nat.testBit_lor, Nat.testBit_shiftLeft, ge_iff_le,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih k, ih (k - step * 2 ^ d)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨hge, h1, h2, h3⟩)
      · have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        exact ⟨h1, h2, lt_trans h3 (by rw [pow_succ]; omega)⟩
      · have hsub : k - start = (k - step * 2 ^ d - start) + step * 2 ^ d := by omega
        have hmod : (k - start) % step = 0 := by
          rw [hsub, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, h2]
        have hdiv : (k - start) / step = (k - step * 2 ^ d - start) / step + 2 ^ d := by
          rw [hsub, Nat.add_mul_div_left _ _ hstep]
        refine ⟨by omega, hmod, ?_⟩
        rw [hdiv, pow_succ]
        omega
    · rintro ⟨h1, h2, h3⟩
      by_cases hlt : (k - start) / step < 2 ^ d
      · exact Or.inl ⟨h1, h2, hlt⟩
      · right
        have hdiv_ge : 2 ^ d ≤ (k - start) / step := by omega
        have hmul_le : step * 2 ^ d ≤ k - start := by
          have := Nat.mul_le_mul_left step hdiv_ge
          have hcancel : step * ((k - start) / step) = k - start := by
            have := Nat.div_add_mod (k - start) step
            omega
          omega
        have hge : step * 2 ^ d ≤ k := by omega
        have hsub : k - start = (k - step * 2 ^ d - start) + step * 2 ^ d := by omega
        have hmod : (k - step * 2 ^ d - start) % step = 0 := by
          have := Nat.add_mod (k - step * 2 ^ d - start) (step * 2 ^ d) step
          rw [← hsub, h2, Nat.mul_mod_right, add_zero, Nat.mod_mod] at this
          exact this.symm
        have hdiv : (k - start) / step = (k - step * 2 ^ d - start) / step + 2 ^ d := by
          rw [hsub, Nat.add_mul_div_left _ _ hstep]
        refine ⟨hge, by omega, hmod, ?_⟩
        rw [pow_succ] at h3
        omega

private def startPlus (q : ℕ) : ℕ :=
  if q % 6 = 1 then q / 6 + q else (5 * q) / 6

private def startMinus (q : ℕ) : ℕ :=
  if q % 6 = 5 then (q + 1) / 6 + q else (5 * q + 1) / 6

private lemma testBit_periodicMask_plus {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hk : k < 9850) :
    (periodicMask (startPlus q) q 12).testBit k = true ↔ q ∣ (6 * k + 1) ∧ q < 6 * k + 1 := by
  have hq_pos : 0 < q := by omega
  have hq2 : q % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hq3 : q % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
  have hcop : Nat.Coprime 6 q := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => by
      have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
      have hq5' : q = 5 := by omega
      subst hq5'
      exact absurd hd (by decide))
  rw [testBit_periodicMask _ _ _ _ hq_pos]
  have h2_12 : 2 ^ 12 = 4096 := by norm_num
  rw [h2_12]
  have hdiv_auto : ∀ s : ℕ, s ≤ k → (k - s) / q < 4096 := by
    intro s _
    have := Nat.div_le_div_right (c := q) (by omega : k - s ≤ 9850)
    have hqle : 9850 / q ≤ 9850 / 5 := Nat.div_le_div_left hq5 (by decide)
    omega
  unfold startPlus
  rcases hq6 with h1 | h5
  · rw [if_pos h1]
    set s := q / 6 + q
    have hstart : 6 * s + 1 = 7 * q := by dsimp [s]; omega
    constructor
    · rintro ⟨hle, hmod, _⟩
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hkt : k = s + q * t := by omega
      have h6 : 6 * k + 1 = q * (6 * t + 7) := by nlinarith
      exact ⟨⟨6 * t + 7, h6⟩, by nlinarith⟩
    · rintro ⟨⟨m, hm⟩, hlt⟩
      have hm_gt1 : 1 < m := by nlinarith
      have hmodm : (q % 6 * (m % 6)) % 6 = 1 := by
        rw [← Nat.mul_mod, ← hm]; omega
      have hm_ge : 7 ≤ m := by
        have hm6 := Nat.mod_lt m (by decide : 0 < 6)
        rw [h1] at hmodm
        omega
      have h7q : 7 * q ≤ 6 * k + 1 := by nlinarith
      have hle : s ≤ k := by omega
      refine ⟨hle, ?_, hdiv_auto _ hle⟩
      have h6sub : 6 * (k - s) = q * (m - 7) := by
        have h1' : 6 * (k - s) + 6 * s = 6 * k := by omega
        have h2' : q * (m - 7) + q * 7 = q * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge]
        linarith
      exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left ⟨m - 7, h6sub⟩)
  · rw [if_neg (by omega)]
    set s := (5 * q) / 6
    have hstart : 6 * s + 1 = 5 * q := by dsimp [s]; omega
    constructor
    · rintro ⟨hle, hmod, _⟩
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hkt : k = s + q * t := by omega
      have h6 : 6 * k + 1 = q * (6 * t + 5) := by nlinarith
      exact ⟨⟨6 * t + 5, h6⟩, by nlinarith⟩
    · rintro ⟨⟨m, hm⟩, hlt⟩
      have hmodm : (q % 6 * (m % 6)) % 6 = 1 := by
        rw [← Nat.mul_mod, ← hm]; omega
      have hm_ge : 5 ≤ m := by
        have hm6 := Nat.mod_lt m (by decide : 0 < 6)
        rw [h5] at hmodm
        omega
      have h5q : 5 * q ≤ 6 * k + 1 := by nlinarith
      have hle : s ≤ k := by omega
      refine ⟨hle, ?_, hdiv_auto _ hle⟩
      have h6sub : 6 * (k - s) = q * (m - 5) := by
        have h1' : 6 * (k - s) + 6 * s = 6 * k := by omega
        have h2' : q * (m - 5) + q * 5 = q * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge]
        linarith
      exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left ⟨m - 5, h6sub⟩)

private lemma testBit_periodicMask_minus {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hk0 : 0 < k) (hk : k < 9850) :
    (periodicMask (startMinus q) q 12).testBit k = true ↔ q ∣ (6 * k - 1) ∧ q < 6 * k - 1 := by
  have hq_pos : 0 < q := by omega
  have hq2 : q % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hq3 : q % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hq6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
  have hcop : Nat.Coprime 6 q := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd => by
      have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
      have hq5' : q = 5 := by omega
      subst hq5'
      exact absurd hd (by decide))
  rw [testBit_periodicMask _ _ _ _ hq_pos]
  have h2_12 : 2 ^ 12 = 4096 := by norm_num
  rw [h2_12]
  have hdiv_auto : ∀ s : ℕ, s ≤ k → (k - s) / q < 4096 := by
    intro s _
    have := Nat.div_le_div_right (c := q) (by omega : k - s ≤ 9850)
    have hqle : 9850 / q ≤ 9850 / 5 := Nat.div_le_div_left hq5 (by decide)
    omega
  unfold startMinus
  rcases hq6 with h1 | h5
  · rw [if_neg (by omega)]
    set s := (5 * q + 1) / 6
    have hstart : 6 * s - 1 = 5 * q := by dsimp [s]; omega
    have hs1 : 1 ≤ 6 * s := by dsimp [s]; omega
    constructor
    · rintro ⟨hle, hmod, _⟩
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hkt : k = s + q * t := by omega
      have h6 : 6 * k - 1 = q * (6 * t + 5) := by
        have h6k : 6 * k = 6 * s + 6 * (q * t) := by omega
        have hmul : q * (6 * t + 5) = 5 * q + 6 * (q * t) := by ring
        omega
      exact ⟨⟨6 * t + 5, h6⟩, by nlinarith⟩
    · rintro ⟨⟨m, hm⟩, hlt⟩
      have hmodm : (q % 6 * (m % 6)) % 6 = 5 := by
        rw [← Nat.mul_mod, ← hm]; omega
      have hm_ge : 5 ≤ m := by
        have hm6 := Nat.mod_lt m (by decide : 0 < 6)
        rw [h1] at hmodm
        omega
      have h5q : 5 * q ≤ 6 * k - 1 := by nlinarith
      have hle : s ≤ k := by omega
      refine ⟨hle, ?_, hdiv_auto _ hle⟩
      have h6sub : 6 * (k - s) = q * (m - 5) := by
        have h1' : 6 * (k - s) + 6 * s = 6 * k := by omega
        have h2' : q * (m - 5) + q * 5 = q * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge]
        omega
      exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left ⟨m - 5, h6sub⟩)
  · rw [if_pos h5]
    set s := (q + 1) / 6 + q
    have hstart : 6 * s - 1 = 7 * q := by dsimp [s]; omega
    have hs1 : 1 ≤ 6 * s := by dsimp [s]; omega
    constructor
    · rintro ⟨hle, hmod, _⟩
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hkt : k = s + q * t := by omega
      have h6 : 6 * k - 1 = q * (6 * t + 7) := by
        have h6k : 6 * k = 6 * s + 6 * (q * t) := by omega
        have hmul : q * (6 * t + 7) = 7 * q + 6 * (q * t) := by ring
        omega
      exact ⟨⟨6 * t + 7, h6⟩, by nlinarith⟩
    · rintro ⟨⟨m, hm⟩, hlt⟩
      have hm_gt1 : 1 < m := by nlinarith
      have hmodm : (q % 6 * (m % 6)) % 6 = 5 := by
        rw [← Nat.mul_mod, ← hm]; omega
      have hm_ge : 7 ≤ m := by
        have hm6 := Nat.mod_lt m (by decide : 0 < 6)
        rw [h5] at hmodm
        omega
      have h7q : 7 * q ≤ 6 * k - 1 := by nlinarith
      have hle : s ≤ k := by omega
      refine ⟨hle, ?_, hdiv_auto _ hle⟩
      have h6sub : 6 * (k - s) = q * (m - 7) := by
        have h1' : 6 * (k - s) + 6 * s = 6 * k := by omega
        have h2' : q * (m - 7) + q * 7 = q * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge]
        omega
      exact Nat.mod_eq_zero_of_dvd (hcop.symm.dvd_of_dvd_mul_left ⟨m - 7, h6sub⟩)

private def compPlus : ℕ :=
  primes51.foldl (fun acc q => acc ||| periodicMask (startPlus q) q 12) 1

private def compMinus : ℕ :=
  primes51.foldl (fun acc q => acc ||| periodicMask (startMinus q) q 12) 1

private lemma testBit_foldl_lor (L : List ℕ) (f : ℕ → ℕ) (init k : ℕ) :
    (L.foldl (fun acc q => acc ||| f q) init).testBit k = true ↔
      init.testBit k = true ∨ ∃ q ∈ L, (f q).testBit k = true := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h0 | ha) | ⟨q, hq, hf⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨q, Or.inr hq, hf⟩
    · rintro (h0 | ⟨q, rfl | hq, hf⟩)
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr hf)
      · exact Or.inr ⟨q, hq, hf⟩

private lemma prime_6k_pm_iff {m : ℕ} (hm2 : 2 ≤ m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (hbound : m < 245 * 245) :
    m.Prime ↔ ¬ ∃ q ∈ primes51, q ∣ m ∧ q < m := by
  constructor
  · intro hp ⟨q, hqL, hqd, hqlt⟩
    have hqP := (primes51_spec q hqL).1
    have := ((Nat.dvd_prime hp).mp hqd).resolve_left hqP.ne_one
    omega
  · intro hno
    by_contra hnot
    let q := m.minFac
    have hqP : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ m := Nat.minFac_dvd m
    have hqsq : q * q ≤ m := by
      have := Nat.minFac_sq_le_self (by omega) hnot
      rwa [sq] at this
    have hqlt : q < m := by nlinarith [hqP.two_le]
    have hq5 : 5 ≤ q := by
      have := hqP.two_le
      by_contra hlt
      interval_cases q
      · exact h2 hqd
      · exact h3 hqd
      · exact absurd hqP (by decide)
    have hq245 : q < 245 := by nlinarith
    exact hno ⟨q, primes51_mem_iff hqP hq5 hq245, hqd, hqlt⟩

private lemma compPlus_testBit_iff {k : ℕ} (hk : k < 9850) :
    compPlus.testBit k = false ↔ Nat.Prime (6 * k + 1) := by
  rw [← Bool.not_eq_true, compPlus, testBit_foldl_lor, Nat.testBit_one_eq_true_iff_self_eq_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.not_prime_one]
  · have hiff := prime_6k_pm_iff (m := 6 * k + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hiff]
    constructor
    · intro hno ⟨q, hqL, hqd, hqlt⟩
      have hqs := primes51_spec q hqL
      exact hno (Or.inr ⟨q, hqL, (testBit_periodicMask_plus hqs.1 hqs.2.1 hk).mpr ⟨hqd, hqlt⟩⟩)
    · intro hno
      rintro (h0 | ⟨q, hqL, hbit⟩)
      · exact hk0 h0
      · have hqs := primes51_spec q hqL
        exact hno ⟨q, hqL, (testBit_periodicMask_plus hqs.1 hqs.2.1 hk).mp hbit⟩

private lemma compMinus_testBit_iff {k : ℕ} (hk : k < 9850) :
    compMinus.testBit k = false ↔ 0 < k ∧ Nat.Prime (6 * k - 1) := by
  rw [← Bool.not_eq_true, compMinus, testBit_foldl_lor, Nat.testBit_one_eq_true_iff_self_eq_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hkpos : 0 < k := by omega
    have hiff := prime_6k_pm_iff (m := 6 * k - 1) (by omega) (by omega) (by omega) (by omega)
    rw [hiff]
    constructor
    · intro hno
      refine ⟨hkpos, ?_⟩
      rintro ⟨q, hqL, hqd, hqlt⟩
      have hqs := primes51_spec q hqL
      exact hno (Or.inr ⟨q, hqL, (testBit_periodicMask_minus hqs.1 hqs.2.1 hkpos hk).mpr ⟨hqd, hqlt⟩⟩)
    · rintro ⟨_, hno⟩
      rintro (h0 | ⟨q, hqL, hbit⟩)
      · exact hk0 h0
      · have hqs := primes51_spec q hqL
        exact hno ⟨q, hqL, (testBit_periodicMask_minus hqs.1 hqs.2.1 hkpos hk).mp hbit⟩

/-! ### Part 3: Depth-14 divide-and-conquer binary tree scanner -/

private def scanTree (d start cp cm mp mm : ℕ) : Option (ℕ × ℕ) :=
  match d with
  | 0 =>
    if start < 9850 then
      let isP := mp % 2 == 0
      let isM := mm % 2 == 0
      let cp' := if isP then cp + 1 else cp
      let cm' := if isM then cm + 1 else cm
      let ok :=
        if isM && cm' <= 3000 then
          if cm' == 1 || cm' == 2 || cm' == 3 || cm' == 6 || cm' == 24 then
            isP && cp' == cm'
          else
            cp' < cm'
        else true
      if ok then some (cp', cm') else none
    else
      some (cp, cm)
  | d + 1 =>
    let half := 2 ^ d
    let mask := (1 <<< half) - 1
    match scanTree d start cp cm (mp &&& mask) (mm &&& mask) with
    | none => none
    | some (cp1, cm1) => scanTree d (start + half) cp1 cm1 (mp >>> half) (mm >>> half)

private def isOkAt (k : ℕ) : Prop :=
  (0 < k ∧ Nat.Prime (6 * k - 1)) → Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1) ≤ 3000 →
    (Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1) ∈ ({1, 2, 3, 6, 24} : Finset ℕ) →
      Nat.Prime (6 * k + 1) ∧
      Nat.count (fun j => Nat.Prime (6 * j + 1)) (k + 1) =
        Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1)) ∧
    (Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1) ∉ ({1, 2, 3, 6, 24} : Finset ℕ) →
      Nat.count (fun j => Nat.Prime (6 * j + 1)) (k + 1) <
        Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1))

private lemma mod_two_eq_zero_iff_testBit_zero (x : ℕ) : (x % 2 == 0) = !x.testBit 0 := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private lemma scanTree_sound (d start cp cm mp mm cp_end cm_end : ℕ)
    (hcp : cp = Nat.count (fun j => Nat.Prime (6 * j + 1)) (min start 9850))
    (hcm : cm = Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (min start 9850))
    (hmp : ∀ i < 2 ^ d, start + i < 9850 → mp.testBit i = compPlus.testBit (start + i))
    (hmm : ∀ i < 2 ^ d, start + i < 9850 → mm.testBit i = compMinus.testBit (start + i))
    (hres : scanTree d start cp cm mp mm = some (cp_end, cm_end)) :
    cp_end = Nat.count (fun j => Nat.Prime (6 * j + 1)) (min (start + 2 ^ d) 9850) ∧
    cm_end = Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (min (start + 2 ^ d) 9850) ∧
    ∀ k, start ≤ k → k < start + 2 ^ d → k < 9850 → isOkAt k := by
  induction d generalizing start cp cm mp mm cp_end cm_end with
  | zero =>
    simp only [scanTree, pow_zero] at hres ⊢
    by_cases hlt : start < 9850
    · rw [if_pos hlt] at hres
      have hmin1 : min start 9850 = start := Nat.min_eq_left hlt.le
      have hmin2 : min (start + 1) 9850 = start + 1 := Nat.min_eq_left (by omega)
      rw [hmin1] at hcp hcm
      rw [hmin2]
      have hbitP : (mp % 2 == 0) = true ↔ Nat.Prime (6 * start + 1) := by
        rw [mod_two_eq_zero_iff_testBit_zero, Bool.not_eq_true']
        have h0 := hmp 0 (by decide) (by omega)
        simp only [add_zero] at h0
        rw [h0]
        exact compPlus_testBit_iff hlt
      have hbitM : (mm % 2 == 0) = true ↔ 0 < start ∧ Nat.Prime (6 * start - 1) := by
        rw [mod_two_eq_zero_iff_testBit_zero, Bool.not_eq_true']
        have h0 := hmm 0 (by decide) (by omega)
        simp only [add_zero] at h0
        rw [h0]
        exact compMinus_testBit_iff hlt
      set isP := (mp % 2 == 0)
      set isM := (mm % 2 == 0)
      set cp' := if isP = true then cp + 1 else cp
      set cm' := if isM = true then cm + 1 else cm
      have hcp' : cp' = Nat.count (fun j => Nat.Prime (6 * j + 1)) (start + 1) := by
        rw [Nat.count_succ, ← hcp]
        dsimp only [cp']
        by_cases h : isP = true
        · rw [if_pos h, if_pos (hbitP.mp h)]
        · rw [if_neg h, if_neg (fun hp => h (hbitP.mpr hp)), add_zero]
      have hcm' : cm' = Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (start + 1) := by
        rw [Nat.count_succ, ← hcm]
        dsimp only [cm']
        by_cases h : isM = true
        · rw [if_pos h, if_pos (hbitM.mp h)]
        · rw [if_neg h, if_neg (fun hm => h (hbitM.mpr hm)), add_zero]
      set ok : Bool :=
        if (isM && decide (cm' ≤ 3000)) = true then
          if (cm' == 1 || cm' == 2 || cm' == 3 || cm' == 6 || cm' == 24) = true then
            isP && cp' == cm'
          else
            decide (cp' < cm')
        else true
      change (if ok = true then some (cp', cm') else none) = some (cp_end, cm_end) at hres
      by_cases hok : ok = true
      · rw [if_pos hok, Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres
        refine ⟨hcp', hcm', ?_⟩
        intro k hk1 hk2 _
        have hks : k = start := by omega
        subst hks
        intro hMk hle3000
        have hisM : isM = true := hbitM.mpr hMk
        have hle_b : cm' ≤ 3000 := by omega
        have hcond : (isM && decide (cm' ≤ 3000)) = true := by simp [hisM, hle_b]
        dsimp only [ok] at hok
        rw [if_pos hcond] at hok
        constructor
        · intro hmem
          have hmem_b : (cm' == 1 || cm' == 2 || cm' == 3 || cm' == 6 || cm' == 24) = true := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rw [← hcm'] at hmem
            rcases hmem with h | h | h | h | h <;> simp [h]
          rw [if_pos hmem_b] at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨hbitP.mp hok.1, by rw [← hcp', ← hcm']; exact hok.2⟩
        · intro hnotmem
          have hmem_b : ¬ (cm' == 1 || cm' == 2 || cm' == 3 || cm' == 6 || cm' == 24) = true := by
            intro hb
            apply hnotmem
            rw [← hcm']
            simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
            omega
          rw [if_neg hmem_b] at hok
          rw [← hcp', ← hcm']
          exact of_decide_eq_true hok
      · rw [if_neg hok] at hres; simp at hres
    · rw [if_neg hlt] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hmin1 : min start 9850 = 9850 := Nat.min_eq_right (by omega)
      have hmin2 : min (start + 1) 9850 = 9850 := Nat.min_eq_right (by omega)
      rw [hmin1] at hcp hcm
      rw [hmin2]
      exact ⟨hcp, hcm, fun k hk1 _ hk3 => by omega⟩
  | succ d ih =>
    simp only [scanTree] at hres
    set half := 2 ^ d
    set mask := (1 <<< half) - 1
    cases hleft : scanTree d start cp cm (mp &&& mask) (mm &&& mask) with
    | none => rw [hleft] at hres; simp at hres
    | some p1 =>
      rw [hleft] at hres
      rcases p1 with ⟨cp1, cm1⟩
      have hmask_bit : ∀ x i : ℕ, i < half → (x &&& mask).testBit i = x.testBit i := by
        intro x i hi
        rw [Nat.testBit_and]
        have hm1 : mask.testBit i = true := by
          dsimp only [mask]
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hi
        rw [hm1, Bool.and_true]
      have hmp1 : ∀ i < 2 ^ d, start + i < 9850 → (mp &&& mask).testBit i = compPlus.testBit (start + i) :=
        fun i hi hlt => (hmask_bit mp i hi).trans (hmp i (lt_trans hi (by rw [pow_succ]; omega)) hlt)
      have hmm1 : ∀ i < 2 ^ d, start + i < 9850 → (mm &&& mask).testBit i = compMinus.testBit (start + i) :=
        fun i hi hlt => (hmask_bit mm i hi).trans (hmm i (lt_trans hi (by rw [pow_succ]; omega)) hlt)
      obtain ⟨hcp1, hcm1, hok1⟩ := ih start cp cm (mp &&& mask) (mm &&& mask) cp1 cm1 hcp hcm hmp1 hmm1 hleft
      have hmp2 : ∀ i < 2 ^ d, start + half + i < 9850 →
          (mp >>> half).testBit i = compPlus.testBit (start + half + i) := by
        intro i hi hlt
        rw [Nat.testBit_shiftRight, add_comm half i]
        have hlt2 : i + half < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have := hmp (i + half) hlt2 (by omega)
        rwa [show start + (i + half) = start + half + i by omega] at this
      have hmm2 : ∀ i < 2 ^ d, start + half + i < 9850 →
          (mm >>> half).testBit i = compMinus.testBit (start + half + i) := by
        intro i hi hlt
        rw [Nat.testBit_shiftRight, add_comm half i]
        have hlt2 : i + half < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have := hmm (i + half) hlt2 (by omega)
        rwa [show start + (i + half) = start + half + i by omega] at this
      obtain ⟨hcp2, hcm2, hok2⟩ := ih (start + half) cp1 cm1 (mp >>> half) (mm >>> half) cp_end cm_end hcp1 hcm1 hmp2 hmm2 hres
      have hpow : start + half + 2 ^ d = start + 2 ^ (d + 1) := by rw [pow_succ]; dsimp [half]; omega
      rw [hpow] at hcp2 hcm2
      refine ⟨hcp2, hcm2, ?_⟩
      intro k hk1 hk2 hk3
      by_cases hmid : k < start + half
      · exact hok1 k hk1 hmid hk3
      · exact hok2 k (by omega) (by rw [hpow]; exact hk2) hk3

private lemma scan_cert :
    (scanTree 14 0 0 0 compPlus compMinus).map Prod.snd = some 3000 := by
  decide

end OMA_A139394_R1_H1

theorem OMA.solution : OMA.R_oeis_a139394_R1.H1 := by
  intro n hn1 hn3000
  have hcert := OMA_A139394_R1_H1.scan_cert
  cases hres : OMA_A139394_R1_H1.scanTree 14 0 0 0 OMA_A139394_R1_H1.compPlus OMA_A139394_R1_H1.compMinus with
  | none => rw [hres] at hcert; simp at hcert
  | some p =>
    rw [hres] at hcert
    rcases p with ⟨cp_end, cm_end⟩
    simp only [Option.map_some, Option.some.injEq] at hcert
    subst hcert
    have hsound := OMA_A139394_R1_H1.scanTree_sound 14 0 0 0
      OMA_A139394_R1_H1.compPlus OMA_A139394_R1_H1.compMinus cp_end 3000
      (by simp) (by simp) (fun i _ _ => by simp) (fun i _ _ => by simp) hres
    have hmin : min (0 + 2 ^ 14) 9850 = 9850 := by decide
    rw [hmin] at hsound
    obtain ⟨_, hcm_9850, hok_all⟩ := hsound
    have hinfP : {j | Nat.Prime (6 * j + 1)}.Infinite := OMA_A139394_R1_H1.infinite_plus
    have hinfM : {j | 0 < j ∧ Nat.Prime (6 * j - 1)}.Infinite := OMA_A139394_R1_H1.infinite_minus
    let k := A024898 n
    have hk_mem : 0 < k ∧ Nat.Prime (6 * k - 1) := Nat.nth_mem_of_infinite hinfM (n - 1)
    have hk_cnt : Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) k = n - 1 :=
      Nat.count_nth_of_infinite hinfM (n - 1)
    have hk_cnt_succ : Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (k + 1) = n := by
      rw [Nat.count_succ, if_pos hk_mem, hk_cnt]
      omega
    have hk_lt : k < 9850 := by
      by_contra hge
      have hle : Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) 9850 ≤
          Nat.count (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) k :=
        Nat.count_monotone (fun j => 0 < j ∧ Nat.Prime (6 * j - 1)) (by omega)
      rw [← hcm_9850, hk_cnt] at hle
      omega
    have hok := hok_all k (Nat.zero_le k) (lt_trans hk_lt (by decide)) hk_lt hk_mem (by omega)
    rw [hk_cnt_succ] at hok
    constructor
    · intro hmem
      obtain ⟨hPk, hcp_eq⟩ := hok.1 hmem
      have hcp_k : Nat.count (fun j => Nat.Prime (6 * j + 1)) k = n - 1 := by
        rw [Nat.count_succ, if_pos hPk] at hcp_eq
        omega
      have hAplus : A024899 n = k := by
        unfold A024899
        rw [← hcp_k]
        exact Nat.nth_count hPk
      unfold a
      rw [hAplus]
      simp [k]
    · intro hnotmem
      have hcp_lt : Nat.count (fun j => Nat.Prime (6 * j + 1)) (k + 1) < n := hok.2 hnotmem
      have hk_lt_plus : k < A024899 n := by
        by_contra hge
        have hle : Nat.count (fun j => Nat.Prime (6 * j + 1)) (A024899 n + 1) ≤
            Nat.count (fun j => Nat.Prime (6 * j + 1)) (k + 1) :=
          Nat.count_monotone (fun j => Nat.Prime (6 * j + 1)) (by omega)
        have hP_nth : Nat.Prime (6 * A024899 n + 1) := Nat.nth_mem_of_infinite hinfP (n - 1)
        have hcnt_nth : Nat.count (fun j => Nat.Prime (6 * j + 1)) (A024899 n) = n - 1 :=
          Nat.count_nth_of_infinite hinfP (n - 1)
        rw [Nat.count_succ, if_pos hP_nth, hcnt_nth] at hle
        omega
      unfold a
      change 0 < (A024899 n : ℤ) - (k : ℤ)
      omega
