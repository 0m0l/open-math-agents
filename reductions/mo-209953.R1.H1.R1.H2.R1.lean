import OMAReductions.R_mo_209953_R1_H1_R1
import Mathlib

/-!
# Composition factors of order divisible by the largest prime

Let `G` be centerless with the class sizes of the alternating group of degree `n`, let `p` be the
largest prime with `p ≤ n`, and let `S` be a nonabelian composition factor of `G` of order
divisible by `p`. We must show that `S` is alternating. This file reduces the claim to two
statements on simple and almost simple groups (`H1`, `H2`), one statement on large primes (`H3`)
and the degrees from 9 to 12 (`H4`).

* `coset_count`, `coset_class`: a counting argument with the normal complement theorem of
  Burnside shows that each coset of a nonabelian minimal normal subgroup has an element that
  moves it with orbit length divisible by `p`.
* `central_or_simple`: if `p ^ 2` divides the group order but no class size, and there is no
  normal subgroup of order prime to `p`, then there is a central element of order `p`, or the
  group is almost simple.
* `core`: with `H1` it follows that `p ^ 2` does not divide the order of `G`.
* `section_prime`: a prime `r < p` that divides the class size of an element of order `p` divides
  the order of `S`. The proof uses coprime action on the kernel of the map onto `S`.
* `section_class_dvd`: class sizes of `S` divide class sizes of `G`.

The Sylvester-Schur block (namespace `SylvesterSchurOMA`) is adapted from the merged proofs
Erdos961.erdos_961.sylvester_schur by @senamakel and mo-449633, following P. Erdos, A theorem of
Sylvester and Schur, J. London Math. Soc. 9 (1934), 282-288.

Credit: @bigdegenenergy
-/

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1

namespace SylvesterSchurOMA
open Nat Finset

/-! ## Step 1: reduction to binomial coefficients -/

/-- The number of primes `≤ k`. -/
lemma pc_card (k : ℕ) :
    Nat.primeCounting k = ((Finset.range (k + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ## Step 2: valuations of `N.choose k` -/

/-- A prime `p` with `p ≤ k`, `N < 3p`, `N < p²` and `2k ≤ N` does not divide `N.choose k`. -/
lemma factorization_choose_eq_zero_of_third {p N k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (h3 : N < 3 * p) (hsq : N < p ^ 2) (h2k : 2 * k ≤ N) :
    (N.choose k).factorization p = 0 := by
  have hkN : k ≤ N := by omega
  have hlog : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  rw [Nat.factorization_choose hp hkN hlog]
  have hk1 : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (N - k) % p = N - k - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : i = 1 := by omega
  subst this
  simp only [pow_one, hk1, hk2]
  omega

/-! ## Step 3: the counting bound -/

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ Nat.primeCounting k := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ Nat.primeCounting k := by
        apply Nat.pow_le_pow_right hN
        rw [pc_card]
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ Nat.primeCounting k := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ Nat.primeCounting k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ Nat.primeCounting k := by ring


/-! ## Step 4a: upper and lower bounds for `N.choose k` -/

lemma pc_mono {a b : ℕ} (h : a ≤ b) : Nat.primeCounting a ≤ Nat.primeCounting b := by
  rw [pc_card, pc_card]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ Nat.primeCounting (Nat.sqrt N) * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ Nat.primeCounting 0 * 4 ^ (min 0 (0 / 3))
    decide
  set f := (N.choose k).factorization with hf
  set m := min k (N / 3) with hm
  rw [← Nat.prod_pow_factorization_choose N k (by omega),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ Nat.sqrt N)]
  apply Nat.mul_le_mul
  · -- small primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ Nat.primeCounting (Nat.sqrt N) := by
          apply Nat.pow_le_pow_right hN
          rw [pc_card]
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  · -- large primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N),
            (if p.Prime ∧ p ≤ m then p else 1) := by
          apply Finset.prod_le_prod'
          intro p hpS
          simp only [Finset.mem_filter, Finset.mem_range] at hpS
          have hp1 : 1 ≤ p := by have := hpS.2; omega
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.1 (show Nat.sqrt N < p by omega)
            exact this
          have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
          rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
          · rw [h0, pow_zero]; split_ifs
            · exact hp1
            · exact le_refl 1
          · have hne : (N.choose k).factorization p ≠ 0 := by rw [← hf]; omega
            have hp : p.Prime := by
              by_contra hnp
              exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
            have hdvd : p ∣ N.choose k := Nat.dvd_of_factorization_pos hne
            have hpk := H p hp hdvd
            have h3 : 3 * p ≤ N := by
              by_contra hlt
              have := factorization_choose_eq_zero_of_third hp hpk (by omega) hsq h2k
              rw [← hf] at this
              omega
            have hpm : p ≤ m := by
              rw [hm]; apply le_min hpk; omega
            have : f p = 1 := by omega
            rw [this, pow_one, if_pos ⟨hp, hpm⟩]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N)).filter
            (fun p => p.Prime ∧ p ≤ m), p := (Finset.prod_filter _ _).symm
      _ ≤ ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.2.1⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ = primorial m := rfl
      _ ≤ 4 ^ m := primorial_le_four_pow m

/-- Lower bound: `4^k N^k ≤ 2k (2k)^k * N.choose k` for `2k ≤ N`. -/
lemma lower_bound {N k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ N) :
    4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * N.choose k := by
  have key : (2 * k).descFactorial k * N ^ k ≤ N.descFactorial k * (2 * k) ^ k := by
    have e1 : N ^ k = ∏ _i ∈ Finset.range k, N := by simp
    have e2 : (2 * k) ^ k = ∏ _i ∈ Finset.range k, (2 * k) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, 2 * k = a + i := ⟨2 * k - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = b + i := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos k)
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k).choose k * N ^ k := Nat.mul_le_mul_right _ h4
    _ = 2 * k * ((2 * k).choose k * N ^ k) := by ring
    _ ≤ 2 * k * (N.choose k * (2 * k) ^ k) := Nat.mul_le_mul_left _ key'
    _ = 2 * k * (2 * k) ^ k * N.choose k := by ring


/-! ## Step 4b: prime counting by the mod-30 wheel -/

lemma pc_eq_count (x : ℕ) : Nat.primeCounting x = Nat.count Nat.Prime (x + 1) := by
  rw [pc_card, Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) : Nat.primeCounting x ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * Nat.primeCounting k < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * Nat.primeCounting k < k := by decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

/-! ## Step 4c: the large-`N` region via counting -/

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  have hpk : Nat.primeCounting k ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - Nat.primeCounting k) * N ^ Nat.primeCounting k ≤ (2 * k) ^ k * N ^ Nat.primeCounting k := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ Nat.primeCounting k := hc
      _ ≤ 2 ^ k * k ^ k * N ^ Nat.primeCounting k := by gcongr
  have h2 : N ^ (k - Nat.primeCounting k) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - Nat.primeCounting k) ≤ (N ^ 2) ^ (k - Nat.primeCounting k) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - Nat.primeCounting k) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - Nat.primeCounting k)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega


/-! ## Step 4d: elementary growth lemmas -/

lemma poly1 : ∀ j ≥ 14, 48 * (j + 3) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly2 : ∀ j ≥ 14, 32 * (j + 4) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly3 : ∀ j ≥ 14, 128 * (j + 8) ^ 2 ≤ 4 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 8) ^ 2 ≤ 2 * (j + 8) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly4 : ∀ j ≥ 14, 8 * (3 * j + 6) ^ 4 ≤ 50625 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h16 : 16 * (3 * (j + 1) + 6) ≤ 17 * (3 * j + 6) := by omega
    have h4 := Nat.pow_le_pow_left h16 4
    rw [mul_pow, mul_pow] at h4
    norm_num at h4
    rw [e]
    generalize (3 * (j + 1) + 6) ^ 4 = y at h4 ⊢
    generalize (3 * j + 6) ^ 4 = x at h4 ih
    generalize 2 ^ j = P at ih ⊢
    omega

/-- `2^(k/4) * 4^k ≤ 5^k`. -/
lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

/-- `2^(k/2) * 2^k ≤ 3^k`. -/
lemma three_pow (k : ℕ) : 2 ^ (k / 2) * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 2 ∧ k = 2 * q + t := ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  have hq : (2 * q + t) / 2 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (2 ^ 2) ^ q ≤ (3 ^ 2) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((2 ^ 2) ^ q * 2 ^ t) = (2 ^ q * (2 ^ 2) ^ q) * 2 ^ t := by ring
    _ ≤ (3 ^ 2) ^ q * 3 ^ t := Nat.mul_le_mul h1 h2


lemma aux_lin (j : ℕ) : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := by nlinarith

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

/-! ## Step 4e: the middle region for `k ≥ 2^14` -/

lemma middle_region {N k : ℕ} (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : False := by
  have hk' : 16384 ≤ k := by norm_num at hk; exact hk
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N := by omega
  set j := Nat.log 2 k with hjdef
  have hj14 : 14 ≤ j := Nat.le_log_of_pow_le (by norm_num) hk
  have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set r := Nat.sqrt N with hrdef
  have hr2 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr30 : 30 ≤ r := Nat.le_sqrt'.2 (by omega)
  set s := Nat.primeCounting r with hsdef
  have hs : s ≤ 18 + r / 3 := by have := pc_wheel hr30; omega
  set L := Nat.log 2 N + 1 with hLdef
  have hNL : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hLb : ∀ e, N < 2 ^ e → L ≤ e := fun e he => by
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) he
    omega
  have hup : 2 * k * N ^ s < 2 ^ (L * (s + 1)) := by
    have h1 : 2 * k < 2 ^ L := by omega
    have h2 : N ^ s ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL.le s
    calc 2 * k * N ^ s < 2 ^ L * (2 ^ L) ^ s :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hLs : L * (s + 1) ≤ 19 * L + L * r / 3 := by
    calc L * (s + 1) ≤ L * (19 + r / 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 19 * L + L * (r / 3) := by ring
      _ ≤ 19 * L + L * r / 3 := by
          have := Nat.mul_div_le_mul_div_assoc L r 3
          omega
  have fin : ∀ E, 2 ^ E ≤ 2 * k * N ^ s → L * (s + 1) ≤ E → False := fun E h1 h2 => by
    have h3 := lt_of_le_of_lt h1 hup
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hstar : 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) :=
    le_trans (lower_bound hk0 h2k) (Nat.mul_le_mul_left _ (choose_le_upper h2k H))
  have hb : N ^ k ≤ 2 * k * (2 * k) ^ k * N ^ s := by
    have hm4 : 4 ^ (min k (N / 3)) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have h1 : N ^ k * 4 ^ k ≤ (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by
      calc N ^ k * 4 ^ k = 4 ^ k * N ^ k := by ring
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) := hstar
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ k) := by gcongr
        _ = (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hkk : 0 < k ^ k := by positivity
  rcases lt_or_ge N (3 * k) with hN3 | hN3
  · -- `N < 3k`
    have hL3 : L ≤ j + 3 := hLb _ (by
      have : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega)
    have hLr : 4 * (L * r) ≤ k := by
      have : (4 * (L * r)) ^ 2 ≤ k ^ 2 := by
        calc (4 * (L * r)) ^ 2 = 16 * L ^ 2 * r ^ 2 := by ring
          _ ≤ 16 * (j + 3) ^ 2 * (3 * k) := by gcongr; omega
          _ = 48 * (j + 3) ^ 2 * k := by ring
          _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly1 j hj14)
          _ ≤ k * k := Nat.mul_le_mul_right _ hjk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
    have hL456 : 456 * L ≤ k := by have := poly1 j hj14; nlinarith
    rcases le_or_gt (2 * N) (5 * k) with h5 | h5
    · -- `2N ≤ 5k`
      have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
      rw [hm] at hstar
      have h1 : 4 ^ k * N ^ k ≤ (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by
        calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (N / 3)) := hstar
          _ ≤ 2 * k * N ^ k * (N ^ s * 4 ^ (N / 3)) := by gcongr
          _ = (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by ring
      have h2 : 4 ^ k ≤ 2 * k * N ^ s * 4 ^ (N / 3) :=
        Nat.le_of_mul_le_mul_right h1 (by positivity)
      have h3 : 4 ^ (k - N / 3) * 4 ^ (N / 3) ≤ (2 * k * N ^ s) * 4 ^ (N / 3) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have h5' : 2 ^ (2 * (k - N / 3)) ≤ 2 * k * N ^ s := by
        rw [pow_mul]; norm_num; exact h4
      apply fin _ h5'
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · -- `5k < 2N < 6k`
      have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
        calc 5 ^ k * k ^ k = (5 * k) ^ k := (mul_pow _ _ _).symm
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = (2 * k * 4 ^ k * N ^ s) * k ^ k := by rw [mul_pow, four_pow_eq]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 : 2 ^ (k / 4) * 4 ^ k ≤ (2 * k * N ^ s) * 4 ^ k := by
        calc 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := five_pow k
          _ ≤ 2 * k * 4 ^ k * N ^ s := h2
          _ = (2 * k * N ^ s) * 4 ^ k := by ring
      apply fin _ (Nat.le_of_mul_le_mul_right h3 (by positivity))
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
  · -- `N ≥ 3k`
    rcases lt_or_ge N (8 * k) with h8 | h8
    · have hL4 : L ≤ j + 4 := hLb _ (by
        have : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : 2 * (L * r) ≤ k := by
        have : (2 * (L * r)) ^ 2 ≤ k ^ 2 := by
          calc (2 * (L * r)) ^ 2 = 4 * L ^ 2 * r ^ 2 := by ring
            _ ≤ 4 * (j + 4) ^ 2 * (8 * k) := by gcongr; omega
            _ = 32 * (j + 4) ^ 2 * k := by ring
            _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly2 j hj14)
            _ ≤ k * k := Nat.mul_le_mul_right _ hjk
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL114 : 114 * L ≤ k := by have := poly2 j hj14; nlinarith
      have h1 : 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by
        calc 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ 3 ^ k * 2 ^ k * k ^ k := by
              gcongr; exact three_pow k
          _ = (6 * k) ^ k := by rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    rcases lt_or_ge N (128 * k) with h128 | h128
    · have hL8 : L ≤ j + 8 := hLb _ (by
        have : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : L * r ≤ 2 * k := by
        have : (L * r) ^ 2 ≤ (2 * k) ^ 2 := by
          calc (L * r) ^ 2 = L ^ 2 * r ^ 2 := by ring
            _ ≤ (j + 8) ^ 2 * (128 * k) := by gcongr; omega
            _ = 128 * (j + 8) ^ 2 * k := by ring
            _ ≤ 4 * 2 ^ j * k := Nat.mul_le_mul_right _ (poly3 j hj14)
            _ ≤ 4 * k * k := by gcongr
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL19 : 19 * L ≤ k := by have := poly3 j hj14; nlinarith
      have h1 : 4 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 4 ^ k * 2 ^ k * k ^ k = (8 * k) ^ k := by
              rw [mul_pow, show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (2 * k) ≤ 2 * k * N ^ s := by rw [pow_mul]; norm_num; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have hL6 : L ≤ 3 * j + 6 := hLb _ (by
        have e1 : (2 * k) ^ 3 < (2 ^ (j + 2)) ^ 3 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          omega
        have e2 : (2 ^ (j + 2)) ^ 3 = 2 ^ (3 * j + 6) := by rw [← pow_mul]; ring_nf
        have e3 : N ≤ N ^ 2 := by nlinarith
        omega)
      have hLr : L * r ≤ 15 * k := by
        have : (L * r) ^ 4 ≤ (15 * k) ^ 4 := by
          calc (L * r) ^ 4 = L ^ 4 * (r ^ 2) ^ 2 := by ring
            _ ≤ (3 * j + 6) ^ 4 * N ^ 2 := by gcongr
            _ ≤ (3 * j + 6) ^ 4 * (2 * k) ^ 3 := by gcongr
            _ = 8 * (3 * j + 6) ^ 4 * k ^ 3 := by ring
            _ ≤ 50625 * 2 ^ j * k ^ 3 := Nat.mul_le_mul_right _ (poly4 j hj14)
            _ ≤ 50625 * k * k ^ 3 := by gcongr
            _ = (15 * k) ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL38 : 38 * L ≤ k := by
        have h1 := poly1 j hj14
        have h2 : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := aux_lin j
        omega
      have h1 : 64 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 64 ^ k * 2 ^ k * k ^ k = (128 * k) ^ k := by
              rw [mul_pow, show (128 : ℕ) = 64 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left h128 k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (6 * k) ≤ 2 * k * N ^ s := by
        have e : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [e, ← pow_mul] at h3; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega

/-! ## Step 5: the finite residue -/

lemma prime_dvd_choose_of_dvd_term {p N k i : ℕ} (hp : p.Prime) (hkp : k < p) (hi : i < k)
    (hd : p ∣ N - i) : p ∣ N.choose k := by
  have h1 : p ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_trans hd (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
  · exact absurd ((Nat.Prime.dvd_factorial hp).1 h) (by omega)
  · exact h

lemma window_ok (g N : ℕ) (hg : 0 < g) :
    ∀ (rest : List ℕ) (a : ℕ), (a :: rest).IsChain (fun x y => y ≤ x + g) → a ≤ N →
      N ≤ (a :: rest).getLastD 0 → ∃ p ∈ a :: rest, p ≤ N ∧ N < p + g
  | [], a, _, h1, h2 => ⟨a, List.mem_cons_self, h1, by simp at h2; omega⟩
  | b :: rest, a, hc, h1, h2 => by
    rw [List.isChain_cons_cons] at hc
    by_cases hN : N < b
    · exact ⟨a, List.mem_cons_self, h1, by omega⟩
    · obtain ⟨p, hp, h⟩ := window_ok g N hg rest b hc.2 (by omega)
        (by simpa using h2)
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

lemma band_ok (L : List ℕ) (lo hi : ℕ) (hlo : 0 < lo) (hpr : ∀ p ∈ L, p.Prime)
    (hch : L.IsChain (fun x y => y ≤ x + lo)) (ha2 : L.headD 0 ≤ 2 * lo) (hb2 : (2 * hi) ^ 3 ≤ L.getLastD 0 ^ 2)
    {N k : ℕ} (hk1 : lo ≤ k) (hk2 : k < hi)
    (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  have hNb : N ≤ L.getLastD 0 := by
    have h3 : (2 * k) ^ 3 ≤ (2 * hi) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : N ^ 2 < L.getLastD 0 ^ 2 := by omega
    exact ((Nat.pow_lt_pow_iff_left (by norm_num)).1 this).le
  cases L with
  | nil =>
    simp at hb2
    have : 0 < (2 * hi) ^ 3 := pow_pos (by omega) 3
    omega
  | cons a rest =>
    simp only [List.headD_cons] at ha2
    obtain ⟨p, hpL, hpN, hNp⟩ := window_ok lo N hlo rest a hch (by omega) hNb
    refine ⟨p, hpr p hpL, by omega, ?_⟩
    exact prime_dvd_choose_of_dvd_term (i := N - p) (hpr p hpL) (by omega) (by omega)
      (by rw [show N - (N - p) = p by omega])

set_option maxRecDepth 100000 in
/-- primes with gaps at most 34 -/
lemma band0_ok {N k : ℕ} (hk1 : 34 ≤ k) (hk2 : k < 64) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [67, 101, 131, 163, 197, 229, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471]
    34 64 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 64 -/
lemma band1_ok {N k : ℕ} (hk1 : 64 ≤ k) (hk2 : k < 128) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [127, 191, 251, 313, 373, 433, 491, 547, 607, 661, 719, 773, 829, 887, 947, 1009, 1069, 1129, 1193, 1249, 1307, 1367, 1429, 1493, 1553, 1613, 1669, 1733, 1789, 1847, 1907, 1951, 2011, 2069, 2131, 2179, 2243, 2297, 2357, 2417, 2477, 2539, 2593, 2657, 2719, 2777, 2837, 2897, 2957, 3019, 3083, 3137, 3191, 3253, 3313, 3373, 3433, 3491, 3547, 3607, 3671, 3733, 3797, 3853, 3917, 3967, 4027, 4091, 4153]
    64 128 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 128 -/
lemma band2_ok {N k : ℕ} (hk1 : 128 ≤ k) (hk2 : k < 256) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [251, 379, 503, 631, 757, 883, 1009, 1129, 1249, 1373, 1499, 1627, 1753, 1879, 2003, 2131, 2251, 2377, 2503, 2621, 2749, 2861, 2971, 3089, 3217, 3343, 3469, 3593, 3719, 3847, 3967, 4093, 4219, 4339, 4463, 4591, 4703, 4831, 4957, 5081, 5209, 5333, 5449, 5573, 5701, 5827, 5953, 6079, 6203, 6329, 6451, 6577, 6703, 6829, 6949, 7069, 7193, 7321, 7433, 7561, 7687, 7793, 7919, 8039, 8167, 8293, 8419, 8543, 8669, 8783, 8893, 9013, 9137, 9257, 9377, 9497, 9623, 9749, 9871, 9973, 10099, 10223, 10343, 10463, 10589, 10711, 10837, 10957, 11083, 11197, 11321, 11447, 11551, 11677]
    128 256 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 256 -/
lemma band3_ok {N k : ℕ} (hk1 : 256 ≤ k) (hk2 : k < 512) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [509, 761, 1013, 1259, 1511, 1759, 2011, 2267, 2521, 2777, 3023, 3271, 3527, 3779, 4027, 4283, 4523, 4759, 5011, 5261, 5507, 5749, 5987, 6229, 6481, 6737, 6991, 7247, 7499, 7753, 8009, 8263, 8513, 8761, 9013, 9257, 9511, 9767, 10009, 10259, 10513, 10753, 11003, 11257, 11503, 11743, 11987, 12241, 12497, 12743, 12983, 13229, 13477, 13729, 13967, 14221, 14461, 14717, 14969, 15217, 15473, 15727, 15973, 16229, 16481, 16729, 16981, 17231, 17483, 17737, 17989, 18233, 18481, 18731, 18979, 19231, 19483, 19739, 19993, 20249, 20483, 20731, 20983, 21227, 21481, 21737, 21991, 22247, 22501, 22751, 23003, 23251, 23497, 23753, 24007, 24251, 24499, 24749, 24989, 25243, 25471, 25717, 25969, 26209, 26459, 26713, 26959, 27211, 27457, 27701, 27953, 28201, 28447, 28703, 28949, 29201, 29453, 29683, 29927, 30181, 30431, 30677, 30931, 31183, 31397, 31649, 31891, 32143, 32381, 32633, 32887]
    256 512 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 512 -/
lemma band4_ok {N k : ℕ} (hk1 : 512 ≤ k) (hk2 : k < 1024) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [1021, 1531, 2039, 2551, 3061, 3571, 4079, 4591, 5101, 5591, 6101, 6607, 7109, 7621, 8123, 8629, 9137, 9649, 10159, 10667, 11177, 11689, 12197, 12703, 13187, 13697, 14207, 14717, 15227, 15739, 16249, 16759, 17257, 17761, 18269, 18773, 19273, 19777, 20287, 20789, 21283, 21787, 22291, 22787, 23297, 23801, 24281, 24793, 25303, 25801, 26309, 26821, 27329, 27827, 28319, 28817, 29327, 29837, 30347, 30859, 31357, 31859, 32371, 32869, 33377, 33889, 34381, 34883, 35393, 35899, 36389, 36901, 37409, 37907, 38393, 38903, 39409, 39901, 40387, 40897, 41399, 41911, 42409, 42901, 43411, 43913, 44417, 44927, 45439, 45949, 46457, 46957, 47459, 47969, 48481, 48991, 49499, 49999, 50503, 51001, 51511, 52021, 52529, 53017, 53527, 54037, 54547, 55057, 55547, 56053, 56543, 57047, 57559, 58067, 58579, 59083, 59581, 60091, 60601, 61099, 61609, 62119, 62627, 63131, 63629, 64123, 64633, 65141, 65651, 66161, 66653, 67157, 67651, 68161, 68669, 69163, 69661, 70163, 70667, 71171, 71671, 72173, 72679, 73189, 73699, 74209, 74719, 75227, 75731, 76243, 76753, 77263, 77773, 78283, 78791, 79301, 79813, 80317, 80819, 81331, 81839, 82351, 82847, 83357, 83869, 84377, 84871, 85381, 85889, 86399, 86869, 87359, 87869, 88379, 88883, 89393, 89899, 90407, 90917, 91423, 91921, 92431, 92941]
    512 1024 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 1024 -/
lemma band5_ok {N k : ℕ} (hk1 : 1024 ≤ k) (hk2 : k < 2048) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [2039, 3061, 4079, 5101, 6121, 7129, 8147, 9161, 10181, 11197, 12211, 13229, 14251, 15271, 16273, 17293, 18313, 19333, 20357, 21379, 22397, 23417, 24439, 25463, 26479, 27487, 28499, 29501, 30517, 31541, 32563, 33587, 34607, 35617, 36637, 37657, 38677, 39679, 40699, 41719, 42743, 43759, 44777, 45779, 46771, 47791, 48809, 49831, 50849, 51871, 52889, 53899, 54919, 55933, 56957, 57977, 58997, 60017, 61031, 62053, 63073, 64091, 65111, 66109, 67129, 68147, 69163, 70183, 71191, 72211, 73189, 74209, 75227, 76249, 77269, 78283, 79301, 80317, 81331, 82351, 83357, 84377, 85381, 86399, 87421, 88427, 89449, 90473, 91493, 92507, 93529, 94547, 95569, 96589, 97613, 98627, 99643, 100649, 101663, 102679, 103703, 104723, 105733, 106753, 107777, 108799, 109819, 110821, 111833, 112843, 113843, 114859, 115883, 116903, 117917, 118931, 119953, 120977, 121997, 123017, 124021, 125029, 126047, 127051, 128053, 129061, 130079, 131101, 132113, 133121, 134129, 135151, 136163, 137183, 138197, 139201, 140221, 141241, 142237, 143261, 144271, 145289, 146309, 147331, 148339, 149351, 150373, 151397, 152419, 153443, 154459, 155473, 156493, 157513, 158537, 159553, 160553, 161573, 162593, 163613, 164627, 165617, 166631, 167641, 168643, 169667, 170689, 171713, 172721, 173743, 174767, 175783, 176807, 177823, 178831, 179849, 180871, 181891, 182899, 183919, 184913, 185923, 186947, 187963, 188983, 189997, 191021, 192043, 193057, 194071, 195089, 196111, 197123, 198139, 199153, 200177, 201193, 202201, 203221, 204233, 205253, 206273, 207293, 208309, 209333, 210347, 211369, 212383, 213407, 214399, 215417, 216431, 217439, 218461, 219467, 220471, 221489, 222511, 223529, 224527, 225529, 226553, 227569, 228593, 229613, 230611, 231631, 232643, 233663, 234683, 235699, 236723, 237737, 238759, 239783, 240797, 241817, 242819, 243839, 244861, 245881, 246899, 247913, 248909, 249923, 250919, 251941, 252949, 253969, 254993, 255989, 257003, 258023, 259033, 260047, 261071, 262079, 263101]
    1024 2048 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 2048 -/
lemma band6_ok {N k : ℕ} (hk1 : 2048 ≤ k) (hk2 : k < 4096) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [4093, 6133, 8179, 10223, 12269, 14303, 16349, 18397, 20443, 22483, 24527, 26573, 28621, 30661, 32707, 34747, 36793, 38839, 40883, 42929, 44971, 47017, 49057, 51071, 53117, 55163, 57203, 59243, 61291, 63337, 65381, 67429, 69473, 71503, 73547, 75583, 77621, 79669, 81707, 83737, 85781, 87811, 89849, 91873, 93913, 95959, 97987, 100019, 102061, 104107, 106129, 108161, 110183, 112223, 114269, 116293, 118297, 120331, 122363, 124367, 126397, 128437, 130483, 132529, 134513, 136559, 138599, 140639, 142673, 144719, 146767, 148793, 150833, 152879, 154927, 156971, 159017, 161059, 163063, 165103, 167149, 169181, 171203, 173249, 175291, 177337, 179383, 181421, 183461, 185491, 187531, 189559, 191599, 193619, 195659, 197699, 199741, 201787, 203821, 205847, 207877, 209917, 211949, 213989, 216037, 218083, 220123, 222163, 224209, 226241, 228281, 230327, 232367, 234383, 236429, 238477, 240517, 242551, 244597, 246643, 248683, 250727, 252767, 254803, 256831, 258871, 260893, 262937, 264977, 267017, 269063, 271109, 273157, 275201, 277247, 279269, 281317, 283303, 285343, 287387, 289423, 291457, 293483, 295517, 297533, 299569, 301601, 303649, 305663, 307711, 309737, 311749, 313783, 315829, 317857, 319901, 321949, 323987, 326023, 328067, 330103, 332147, 334189, 336227, 338269, 340297, 342343, 344371, 346417, 348463, 350503, 352549, 354587, 356621, 358669, 360653, 362693, 364739, 366787, 368833, 370879, 372917, 374953, 376969, 379013, 381061, 383107, 385153, 387199, 389231, 391273, 393311, 395323, 397361, 399409, 401417, 403439, 405487, 407527, 409573, 411617, 413653, 415697, 417737, 419777, 421807, 423853, 425899, 427939, 429973, 432007, 434039, 436087, 438133, 440179, 442217, 444253, 446293, 448321, 450367, 452401, 454417, 456461, 458501, 460543, 462589, 464621, 466651, 468697, 470731, 472763, 474811, 476851, 478897, 480941, 482971, 484999, 487021, 489061, 491083, 493127, 495161, 497197, 499229, 501271, 503317, 505357, 507401, 509449, 511487, 513533, 515579, 517619, 519667, 521707, 523741, 525781, 527819, 529847, 531877, 533921, 535967, 538001, 540041, 542083, 544129, 546173, 548221, 550267, 552301, 554347, 556373, 558421, 560459, 562501, 564533, 566567, 568609, 570649, 572687, 574733, 576769, 578803, 580843, 582887, 584923, 586961, 588977, 591023, 593071, 595117, 597137, 599153, 601201, 603227, 605261, 607309, 609337, 611333, 613381, 615427, 617473, 619511, 621541, 623563, 625609, 627643, 629689, 631733, 633781, 635821, 637841, 639857, 641897, 643927, 645973, 648019, 650059, 652087, 654127, 656171, 658219, 660251, 662287, 664331, 666353, 668347, 670379, 672379, 674419, 676463, 678499, 680539, 682547, 684587, 686611, 688657, 690689, 692729, 694763, 696811, 698849, 700897, 702937, 704983, 707029, 709057, 711097, 713129, 715171, 717191, 719239, 721283, 723319, 725359, 727399, 729413, 731447, 733489, 735533, 737573, 739621, 741667]
    2048 4096 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 4096 -/
lemma band7_ok {N k : ℕ} (hk1 : 4096 ≤ k) (hk2 : k < 8192) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [8191, 12281, 16369, 20443, 24533, 28627, 32719, 36809, 40903, 44987, 49081, 53173, 57269, 61363, 65449, 69539, 73613, 77699, 81773, 85853, 89939, 94033, 98129, 102217, 106307, 110359, 114451, 118543, 122611, 126703, 130787, 134873, 138967, 143063, 147151, 151247, 155333, 159421, 163517, 167611, 171707, 175783, 179849, 183943, 188029, 192121, 196201, 200297, 204377, 208469, 212561, 216653, 220747, 224831, 228923, 232987, 237073, 241169, 245261, 249341, 253433, 257519, 261601, 265621, 269713, 273803, 277897, 281993, 286073, 290161, 294251, 298343, 302429, 306517, 310591, 314651, 318743, 322807, 326903, 330997, 335089, 339173, 343267, 347359, 351437, 355529, 359621, 363691, 367781, 371873, 375967, 380059, 384151, 388237, 392333, 396427, 400523, 404597, 408691, 412771, 416851, 420941, 425027, 429119, 433207, 437293, 441361, 445453, 449549, 453643, 457739, 461819, 465901, 469993, 474077, 478171, 482263, 486349, 490421, 494497, 498583, 502669, 506743, 510827, 514903, 518989, 523049, 527143, 531239, 535333, 539401, 543497, 547583, 551671, 555767, 559859, 563947, 568033, 572107, 576203, 580291, 584387, 588481, 592577, 596671, 600751, 604837, 608903, 612977, 617059, 621143, 625237, 629311, 633407, 637499, 641581, 645661, 649751, 653831, 657911, 662003, 666091, 670177, 674273, 678367, 682463, 686551, 690629, 694721, 698779, 702869, 706961, 711049, 715123, 719203, 723293, 727369, 731447, 735533, 739621, 743711, 747781, 751871, 755959, 760043, 764131, 768221, 772313, 776401, 780469, 784561, 788651, 792731, 796819, 800909, 804997, 809093, 813167, 817237, 821333, 825421, 829511, 833597, 837679, 841751, 845833, 849923, 854017, 858113, 862207, 866293, 870367, 874459, 878551, 882631, 886667, 890761, 894811, 898897, 902987, 907073, 911167, 915259, 919351, 923441, 927533, 931621, 935717, 939793, 943871, 947963, 952057, 956147, 960229, 964309, 968389, 972481, 976571, 980641, 984733, 988829, 992923, 997019, 1001107, 1005203, 1009291, 1013377, 1017473, 1021561, 1025653, 1029731, 1033807, 1037903, 1041991, 1046081, 1050169, 1054259, 1058353, 1062443, 1066531, 1070621, 1074713, 1078807, 1082891, 1086937, 1091033, 1095119, 1099199, 1103293, 1107389, 1111457, 1115551, 1119623, 1123709, 1127803, 1131883, 1135969, 1139993, 1144081, 1148177, 1152233, 1156327, 1160413, 1164503, 1168553, 1172579, 1176673, 1180757, 1184839, 1188931, 1193021, 1197113, 1201201, 1205293, 1209379, 1213469, 1217561, 1221653, 1225729, 1229807, 1233899, 1237993, 1242089, 1246181, 1250273, 1254367, 1258457, 1262543, 1266631, 1270679, 1274773, 1278857, 1282951, 1287047, 1291139, 1295221, 1299317, 1303411, 1307507, 1311599, 1315673, 1319743, 1323799, 1327889, 1331969, 1336057, 1340153, 1344227, 1348313, 1352389, 1356473, 1360537, 1364633, 1368727, 1372799, 1376839, 1380931, 1385023, 1389107, 1393193, 1397287, 1401377, 1405451, 1409543, 1413623, 1417699, 1421779, 1425863, 1429951, 1434031, 1438123, 1442209, 1446301, 1450391, 1454477, 1458547, 1462631, 1466719, 1470797, 1474877, 1478963, 1483049, 1487131, 1491227, 1495321, 1499413, 1503503, 1507591, 1511687, 1515757, 1519831, 1523917, 1528013, 1532107, 1536191, 1540249, 1544341, 1548433, 1552517, 1556609, 1560683, 1564777, 1568873, 1572929, 1577021, 1581113, 1585201, 1589297, 1593379, 1597469, 1601563, 1605631, 1609717, 1613813, 1617893, 1621979, 1626073, 1630169, 1634257, 1638353, 1642447, 1646543, 1650637, 1654733, 1658827, 1662901, 1666991, 1671077, 1675139, 1679233, 1683317, 1687393, 1691479, 1695559, 1699651, 1703731, 1707791, 1711859, 1715927, 1720003, 1724083, 1728179, 1732273, 1736369, 1740461, 1744549, 1748639, 1752721, 1756817, 1760897, 1764979, 1769069, 1773157, 1777247, 1781341, 1785431, 1789519, 1793611, 1797673, 1801769, 1805863, 1809953, 1814047, 1818109, 1822189, 1826281, 1830349, 1834439, 1838531, 1842619, 1846711, 1850803, 1854899, 1858973, 1863067, 1867157, 1871249, 1875337, 1879429, 1883513, 1887607, 1891679, 1895767, 1899847, 1903931, 1908013, 1912093, 1916183, 1920271, 1924343, 1928419, 1932503, 1936579, 1940663, 1944737, 1948801, 1952893, 1956979, 1961059, 1965133, 1969223, 1973317, 1977407, 1981493, 1985587, 1989683, 1993763, 1997851, 2001919, 2006009, 2010103, 2014193, 2018287, 2022359, 2026447, 2030533, 2034619, 2038703, 2042797, 2046893, 2050987, 2055071, 2059157, 2063251, 2067337, 2071429, 2075483, 2079577, 2083643, 2087717, 2091809, 2095867, 2099963]
    4096 8192 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

set_option maxRecDepth 100000 in
/-- primes with gaps at most 8192 -/
lemma band8_ok {N k : ℕ} (hk1 : 8192 ≤ k) (hk2 : k < 16384) (h2k : 2 * k ≤ N)
    (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k :=
  band_ok [16381, 24571, 32749, 40939, 49123, 57301, 65479, 73651, 81839, 90031, 98221, 106411, 114601, 122789, 130981, 139169, 147353, 155539, 163729, 171917, 180097, 188281, 196459, 204641, 212827, 220973, 229157, 237343, 245533, 253717, 261887, 270073, 278261, 286453, 294641, 302833, 311021, 319211, 327401, 335591, 343771, 351959, 360091, 368279, 376471, 384641, 392831, 401017, 409187, 417379, 425563, 433747, 441937, 450127, 458317, 466483, 474671, 482863, 491041, 499229, 507421, 515611, 523801, 531989, 540181, 548371, 556559, 564713, 572903, 581089, 589273, 597451, 605641, 613829, 622019, 630197, 638371, 646549, 654739, 662917, 671093, 679279, 687461, 695641, 703819, 712007, 720197, 728383, 736511, 744701, 752891, 761069, 769261, 777451, 785641, 793813, 801989, 810151, 818341, 826499, 834671, 842857, 851041, 859223, 867413, 875593, 883783, 891967, 900157, 908321, 916511, 924697, 932887, 941041, 949213, 957403, 965567, 973759, 981949, 990137, 998329, 1006513, 1014697, 1022881, 1031057, 1039249, 1047419, 1055611, 1063781, 1071943, 1080119, 1088309, 1096499, 1104683, 1112857, 1121047, 1129229, 1137407, 1145593, 1153777, 1161949, 1170139, 1178297, 1186489, 1194679, 1202867, 1211059, 1219241, 1227431, 1235593, 1243783, 1251961, 1260143, 1268327, 1276511, 1284691, 1292857, 1301033, 1309219, 1317409, 1325581, 1333751, 1341931, 1350119, 1358309, 1366493, 1374683, 1382861, 1391051, 1399231, 1407409, 1415591, 1423781, 1431967, 1440119, 1448309, 1456501, 1464689, 1472869, 1481047, 1489231, 1497421, 1505611, 1513777, 1521937, 1530107, 1538293, 1546477, 1554659, 1562833, 1571023, 1579187, 1587361, 1595527, 1603711, 1611901, 1620071, 1628261, 1636423, 1644611, 1652801, 1660963, 1669147, 1677337, 1685527, 1693711, 1701901, 1710091, 1718281, 1726471, 1734647, 1742809, 1750999, 1759181, 1767373, 1775563, 1783751, 1791943, 1800121, 1808309, 1816489, 1824679, 1832863, 1841039, 1849231, 1857407, 1865587, 1873771, 1881961, 1890149, 1898317, 1906481, 1914673, 1922863, 1931053, 1939243, 1947431, 1955609, 1963799, 1971967, 1980113, 1988299, 1996487, 2004679, 2012849, 2021029, 2029207, 2037391, 2045569, 2053757, 2061923, 2070091, 2078243, 2086433, 2094623, 2102809, 2110981, 2119171, 2127347, 2135537, 2143711, 2151899, 2160061, 2168239, 2176423, 2184583, 2192761, 2200949, 2209117, 2217301, 2225491, 2233657, 2241809, 2249987, 2258177, 2266343, 2274523, 2282711, 2290901, 2299093, 2307281, 2315471, 2323631, 2331781, 2339969, 2348161, 2356351, 2364521, 2372687, 2380877, 2389067, 2397259, 2405443, 2413613, 2421791, 2429983, 2438173, 2446363, 2454539, 2462731, 2470903, 2479069, 2487259, 2495443, 2503597, 2511779, 2519969, 2528161, 2536343, 2544523, 2552713, 2560891, 2569079, 2577241, 2585417, 2593609, 2601787, 2609963, 2618117, 2626307, 2634493, 2642639, 2650829, 2659001, 2667193, 2675369, 2683561, 2691743, 2699911, 2708099, 2716289, 2724481, 2732671, 2740853, 2749031, 2757221, 2765387, 2773579, 2781749, 2789939, 2798129, 2806291, 2814481, 2822669, 2830859, 2839049, 2847227, 2855399, 2863591, 2871767, 2879927, 2888117, 2896297, 2904487, 2912659, 2920837, 2929009, 2937173, 2945359, 2953537, 2961727, 2969903, 2978089, 2986259, 2994449, 3002641, 3010831, 3019019, 3027187, 3035371, 3043559, 3051751, 3059921, 3068111, 3076289, 3084481, 3092669, 3100861, 3109031, 3117223, 3125387, 3133547, 3141713, 3149903, 3158087, 3166279, 3174467, 3182659, 3190829, 3199013, 3207199, 3215383, 3223567, 3231757, 3239947, 3248137, 3256327, 3264491, 3272681, 3280867, 3289043, 3297209, 3305389, 3313577, 3321763, 3329939, 3338131, 3346309, 3354493, 3362683, 3370849, 3379037, 3387203, 3395369, 3403559, 3411743, 3419921, 3428099, 3436291, 3444481, 3452671, 3460819, 3468991, 3477161, 3485353, 3493541, 3501733, 3509917, 3518101, 3526283, 3534473, 3542657, 3550843, 3559019, 3567211, 3575371, 3583543, 3591733, 3599899, 3608071, 3616259, 3624443, 3632633, 3640823, 3649003, 3657187, 3665377, 3673529, 3681719, 3689911, 3698099, 3706259, 3714439, 3722629, 3730817, 3739009, 3747197, 3755387, 3763567, 3771751, 3779929, 3788117, 3796307, 3804491, 3812663, 3820853, 3828973, 3837151, 3845341, 3853529, 3861721, 3869881, 3878051, 3886237, 3894419, 3902609, 3910787, 3918949, 3927139, 3935311, 3943481, 3951611, 3959803, 3967993, 3976183, 3984347, 3992533, 4000723, 4008887, 4017067, 4025249, 4033423, 4041601, 4049789, 4057969, 4066151, 4074319, 4082489, 4090679, 4098869, 4107029, 4115213, 4123387, 4131577, 4139767, 4147943, 4156093, 4164271, 4172431, 4180621, 4188803, 4196993, 4205183, 4213369, 4221551, 4229741, 4237927, 4246111, 4254277, 4262459, 4270639, 4278829, 4286987, 4295177, 4303361, 4311551, 4319743, 4327913, 4336103, 4344283, 4352473, 4360663, 4368823, 4377001, 4385159, 4393321, 4401497, 4409687, 4417813, 4425997, 4434181, 4442363, 4450553, 4458739, 4466923, 4475083, 4483273, 4491439, 4499623, 4507799, 4515943, 4524097, 4532267, 4540439, 4548631, 4556813, 4565003, 4573183, 4581331, 4589521, 4597709, 4605901, 4614067, 4622257, 4630447, 4638631, 4646821, 4655009, 4663201, 4671389, 4679581, 4687769, 4695953, 4704127, 4712317, 4720501, 4728677, 4736861, 4745051, 4753219, 4761403, 4769593, 4777781, 4785961, 4794151, 4802339, 4810517, 4818691, 4826867, 4835057, 4843247, 4851397, 4859581, 4867771, 4875943, 4884127, 4892309, 4900501, 4908691, 4916869, 4925029, 4933207, 4941383, 4949551, 4957739, 4965923, 4974097, 4982273, 4990463, 4998647, 5006839, 5014979, 5023169, 5031361, 5039549, 5047739, 5055923, 5064091, 5072269, 5080451, 5088631, 5096813, 5104993, 5113169, 5121359, 5129489, 5137681, 5145871, 5154049, 5162233, 5170411, 5178599, 5186777, 5194967, 5203157, 5211347, 5219537, 5227727, 5235917, 5244103, 5252281, 5260469, 5268647, 5276833, 5284999, 5293181, 5301367, 5309539, 5317703, 5325869, 5334047, 5342237, 5350417, 5358607, 5366791, 5374973, 5383159, 5391349, 5399531, 5407693, 5415881, 5424053, 5432239, 5440427, 5448617, 5456807, 5464981, 5473147, 5481323, 5489513, 5497697, 5505889, 5514079, 5522261, 5530439, 5538581, 5546771, 5554951, 5563127, 5571283, 5579461, 5587627, 5595817, 5604007, 5612179, 5620369, 5628533, 5636693, 5644861, 5653049, 5661217, 5669387, 5677571, 5685763, 5693921, 5702063, 5710223, 5718413, 5726587, 5734747, 5742937, 5751113, 5759267, 5767453, 5775617, 5783807, 5791993, 5800159, 5808349, 5816521, 5824703, 5832847, 5841029, 5849203, 5857381, 5865571, 5873761, 5881919, 5890111, 5898293, 5906449, 5914627, 5922811, 5930963, 5939149]
    8192 16384 (by norm_num)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      norm_num)
    (by decide) (by decide) (by decide) hk1 hk2 h2k hsm

lemma small_bound {N k B : ℕ} (hB : 2 ^ k * k ! < B ^ (k - Nat.primeCounting k)) (hpk : Nat.primeCounting k ≤ k)
    (hBN : B ≤ N) (hc : N ^ k ≤ 2 ^ k * k ! * N ^ Nat.primeCounting k) (hN : 0 < N) : False := by
  have h1 : N ^ k = N ^ (k - Nat.primeCounting k) * N ^ Nat.primeCounting k := by rw [← pow_add, Nat.sub_add_cancel hpk]
  have h2 : B ^ (k - Nat.primeCounting k) ≤ N ^ (k - Nat.primeCounting k) := Nat.pow_le_pow_left hBN _
  have h3 : 2 ^ k * k ! * N ^ Nat.primeCounting k < B ^ (k - Nat.primeCounting k) * N ^ Nat.primeCounting k :=
    Nat.mul_lt_mul_of_pos_right hB (by positivity)
  have h4 : B ^ (k - Nat.primeCounting k) * N ^ Nat.primeCounting k ≤ N ^ k := by rw [h1]; exact Nat.mul_le_mul_right _ h2
  omega

set_option maxRecDepth 100000 in
lemma small_table : ∀ k < 34, 1 ≤ k → Nat.primeCounting k ≤ k ∧ 2 ^ k * k ! < (([0, 3, 9, 49, 20, 62, 36, 87, 57, 46, 40, 66, 58, 91, 79, 71, 66, 93, 86, 119, 109, 101, 95, 125, 117, 111, 107, 103, 99, 123, 119, 146, 140, 136] : List ℕ).getD k 0) ^ (k - Nat.primeCounting k) := by
  decide

set_option maxRecDepth 100000 in
lemma small_witness : ∀ k < 34, ∀ N < 147, 1 ≤ k → 2 * k ≤ N → N < ([0, 3, 9, 49, 20, 62, 36, 87, 57, 46, 40, 66, 58, 91, 79, 71, 66, 93, 86, 119, 109, 101, 95, 125, 117, 111, 107, 103, 99, 123, 119, 146, 140, 136] : List ℕ).getD k 0 →
    ∃ i < k, k < ([2, 2, 2, 3, 2, 5, 3, 7, 2, 3, 5, 11, 3, 13, 7, 5, 2, 17, 3, 19, 5, 7, 11, 23, 3, 5, 13, 3, 7, 29, 5, 31, 2, 11, 17, 7, 3, 37, 19, 13, 5, 41, 7, 43, 11, 5, 23, 47, 3, 7, 5, 17, 13, 53, 3, 11, 7, 19, 29, 59, 5, 61, 31, 7, 2, 13, 11, 67, 17, 23, 7, 71, 3, 73, 37, 5, 19, 11, 13, 79, 5, 3, 41, 83, 7, 17, 43, 29, 11, 89, 5, 13, 23, 31, 47, 19, 3, 97, 7, 11, 5, 101, 17, 103, 13, 7, 53, 107, 3, 109, 11, 37, 7, 113, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 127, 2, 43, 13, 131, 11, 19, 67, 5, 17, 137, 23, 139, 7, 47, 71, 13, 3, 29, 73] : List ℕ).getD (N - i) 0 := by
  decide

set_option maxRecDepth 100000 in
lemma lpf_mem : ∀ j < 147, 2 ≤ j → ([2, 2, 2, 3, 2, 5, 3, 7, 2, 3, 5, 11, 3, 13, 7, 5, 2, 17, 3, 19, 5, 7, 11, 23, 3, 5, 13, 3, 7, 29, 5, 31, 2, 11, 17, 7, 3, 37, 19, 13, 5, 41, 7, 43, 11, 5, 23, 47, 3, 7, 5, 17, 13, 53, 3, 11, 7, 19, 29, 59, 5, 61, 31, 7, 2, 13, 11, 67, 17, 23, 7, 71, 3, 73, 37, 5, 19, 11, 13, 79, 5, 3, 41, 83, 7, 17, 43, 29, 11, 89, 5, 13, 23, 31, 47, 19, 3, 97, 7, 11, 5, 101, 17, 103, 13, 7, 53, 107, 3, 109, 11, 37, 7, 113, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 127, 2, 43, 13, 131, 11, 19, 67, 5, 17, 137, 23, 139, 7, 47, 71, 13, 3, 29, 73] : List ℕ).getD j 0 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) ∧ ([2, 2, 2, 3, 2, 5, 3, 7, 2, 3, 5, 11, 3, 13, 7, 5, 2, 17, 3, 19, 5, 7, 11, 23, 3, 5, 13, 3, 7, 29, 5, 31, 2, 11, 17, 7, 3, 37, 19, 13, 5, 41, 7, 43, 11, 5, 23, 47, 3, 7, 5, 17, 13, 53, 3, 11, 7, 19, 29, 59, 5, 61, 31, 7, 2, 13, 11, 67, 17, 23, 7, 71, 3, 73, 37, 5, 19, 11, 13, 79, 5, 3, 41, 83, 7, 17, 43, 29, 11, 89, 5, 13, 23, 31, 47, 19, 3, 97, 7, 11, 5, 101, 17, 103, 13, 7, 53, 107, 3, 109, 11, 37, 7, 113, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 127, 2, 43, 13, 131, 11, 19, 67, 5, 17, 137, 23, 139, 7, 47, 71, 13, 3, 29, 73] : List ℕ).getD j 0 ∣ j := by
  decide

lemma smallPrimes_prime : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ), p.Prime := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

lemma bnd_le (k : ℕ) (hk : k < 34) (hk1 : 1 ≤ k) : ([0, 3, 9, 49, 20, 62, 36, 87, 57, 46, 40, 66, 58, 91, 79, 71, 66, 93, 86, 119, 109, 101, 95, 125, 117, 111, 107, 103, 99, 123, 119, 146, 140, 136] : List ℕ).getD k 0 ≤ 147 := by
  interval_cases k <;> decide

/-- **Sylvester–Schur** in binomial form. -/
theorem sylvester (k N : ℕ) (hk : 0 < k) (h2k : 2 * k ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hcon
  have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h
    exact hcon ⟨p, hp, by omega, hd⟩
  rcases lt_or_ge k 34 with hk34 | hk34
  · obtain ⟨hpk, hB⟩ := small_table k hk34 hk
    rcases lt_or_ge N (([0, 3, 9, 49, 20, 62, 36, 87, 57, 46, 40, 66, 58, 91, 79, 71, 66, 93, 86, 119, 109, 101, 95, 125, 117, 111, 107, 103, 99, 123, 119, 146, 140, 136] : List ℕ).getD k 0) with hNB | hNB
    · have h147 := bnd_le k hk34 hk
      obtain ⟨i, hi, hki⟩ := small_witness k hk34 N (by omega) hk h2k hNB
      obtain ⟨hmem, hdvd⟩ := lpf_mem (N - i) (by omega) (by omega)
      have hq := smallPrimes_prime _ hmem
      exact hcon ⟨_, hq, hki, prime_dvd_choose_of_dvd_term hq hki hi hdvd⟩
    · exact small_bound hB hpk hNB (counting_bound h2k (by omega) H) (by omega)
  · have hsm := not_large_region hk34 h2k H
    rcases lt_or_ge k 16384 with hkb | hkb
    · apply hcon

      rcases lt_or_ge k 64 with h0 | h0
      · exact band0_ok (by omega) h0 h2k hsm
      rcases lt_or_ge k 128 with h1 | h1
      · exact band1_ok (by omega) h1 h2k hsm
      rcases lt_or_ge k 256 with h2 | h2
      · exact band2_ok (by omega) h2 h2k hsm
      rcases lt_or_ge k 512 with h3 | h3
      · exact band3_ok (by omega) h3 h2k hsm
      rcases lt_or_ge k 1024 with h4 | h4
      · exact band4_ok (by omega) h4 h2k hsm
      rcases lt_or_ge k 2048 with h5 | h5
      · exact band5_ok (by omega) h5 h2k hsm
      rcases lt_or_ge k 4096 with h6 | h6
      · exact band6_ok (by omega) h6 h2k hsm
      rcases lt_or_ge k 8192 with h7 | h7
      · exact band7_ok (by omega) h7 h2k hsm
      exact band8_ok (by omega) hkb h2k hsm
    · exact middle_region (by norm_num; omega) h2k hsm H

end SylvesterSchurOMA

open OMA.S_mo_209953
open Subgroup MulAction
open scoped Pointwise commutatorElement

theorem dvd_multiset_prod {t : ℕ} (ht : t.Prime) (s : Multiset ℕ) (h : t ∣ s.prod) :
    ∃ a ∈ s, t ∣ a := ht.prime.exists_mem_multiset_dvd h

theorem sum_mono {a b : Multiset ℕ} (h : a ≤ b) : a.sum ≤ b.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

/-- prime divisors of a centralizer order in the symmetric group -/
theorem prime_dvd_centralizer {n t : ℕ} (ht : t.Prime) (g : Equiv.Perm (Fin n))
    (h : t ∣ Nat.card (centralizer {g})) :
    t ≤ n - g.cycleType.sum ∨ (∃ a ∈ g.cycleType, t ∣ a) ∨ ∃ a ∈ g.cycleType, t ≤ g.cycleType.count a := by
  rw [Equiv.Perm.nat_card_centralizer] at h
  rcases (Nat.Prime.dvd_mul ht).mp h with h | h
  · rcases (Nat.Prime.dvd_mul ht).mp h with h | h
    · left; simpa using ht.dvd_factorial.mp h
    · right; left; exact dvd_multiset_prod ht _ h
  · right; right
    obtain ⟨a, ha, h⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp h
    exact ⟨a, Multiset.mem_toFinset.mp ha, ht.dvd_factorial.mp h⟩

theorem count_bound (s : Multiset ℕ) (h2 : ∀ a ∈ s, 2 ≤ a) (a : ℕ) (ha : a ∈ s) :
    2 * s.count a ≤ s.sum := by
  have h1 : Multiset.replicate (s.count a) a ≤ s := Multiset.le_count_iff_replicate_le.mp le_rfl
  have h3 := sum_mono h1
  rw [Multiset.sum_replicate, smul_eq_mul] at h3
  have := Nat.mul_le_mul_left (s.count a) (h2 a ha)
  omega

theorem pow_ne_one_mod {p t k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : t.Prime) (h2 : t ≠ 2)
    (htp : t < p) (hk0 : k ≠ 0) (hk : k ≤ 2) : ¬ t ^ k ≡ 1 [MOD p] := by
  intro h
  have ht2 := ht.two_le
  have hd : p ∣ t ^ k - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ht.pos)).mp h.symm
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl
  · have := Nat.le_of_dvd (by simp; omega) hd
    simp at this; omega
  · have e : t ^ 2 - 1 = (t + 1) * (t - 1) := by
      have := Nat.sq_sub_sq t 1; simpa using this
    rw [e] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have h3 := Nat.le_of_dvd (by omega) h
      have h4 : t + 1 = p := by omega
      have o1 := ht.eq_two_or_odd'.resolve_left h2
      have o2 := hp.eq_two_or_odd'.resolve_left (by omega)
      rw [← h4] at o2
      obtain ⟨a, ha⟩ := o1; obtain ⟨b, hb⟩ := o2; omega
    · have := Nat.le_of_dvd (by omega) h
      omega

theorem fact_fac {n t : ℕ} (ht : t.Prime) (h2 : t ≠ 2) (h3 : n < 3 * t) (hn : 8 ≤ n) :
    (n.factorial).factorization t ≤ 2 := by
  have h3t : 3 ≤ t := by have := ht.two_le; omega
  have hsq : n < t ^ 2 := by nlinarith
  rw [Nat.factorization_factorial ht (b := 2)
    (lt_of_lt_of_le (Nat.log_lt_of_lt_pow (by omega) hsq) le_rfl)]
  simp
  have : n / t < 3 := Nat.div_lt_of_lt_mul (by omega)
  omega

/-- The arithmetic of class sizes. -/
theorem no_class (SS : ∀ k N : ℕ, 0 < k → 2 * k ≤ N → ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k)
    {n p : ℕ} (hn : 8 ≤ n) (hp : p.Prime) (hpn : p ≤ n) (hnp : n < 2 * p)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) (g : Equiv.Perm (Fin n)) (hg : g ≠ 1)
    (N : ℕ) (hN : ∀ t : ℕ, t.Prime → t ≠ 2 → N.factorization t +
      (Nat.card (centralizer {g})).factorization t = (n.factorial).factorization t)
    (hone : ∀ t : ℕ, t.Prime → t ^ N.factorization t ≡ 1 [MOD p]) : False := by
  have hp5 : 5 ≤ p := by omega
  have hc0 : Nat.card (centralizer {g}) ≠ 0 := Nat.card_pos.ne'
  have hsum : g.cycleType.sum ≤ n := by simpa using g.sum_cycleType_le
  have h2 : ∀ a ∈ g.cycleType, 2 ≤ a := fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha
  have hs0 : 2 ≤ g.cycleType.sum := by
    have : g.cycleType ≠ 0 := by simpa using hg
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero this
    exact (h2 a ha).trans (Multiset.le_sum_of_mem ha)
  have hpc : p ∣ Nat.card (centralizer {g}) := by
    by_contra hcon
    have h := hN p hp (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd hcon, add_zero] at h
    have h0 := hone p hp
    have hpos : 0 < (n.factorial).factorization p :=
      hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (hp.dvd_factorial.mpr hpn)
    rw [h] at h0
    have h1 : p ∣ p ^ (n.factorial).factorization p := dvd_pow_self p hpos.ne'
    have h3 := (Nat.modEq_zero_iff_dvd.mpr h1).symm.trans h0
    have := (Nat.modEq_iff_dvd' (by omega)).mp h3
    simp at this; omega
  set s := g.cycleType.sum with hs
  have hcase : p ≤ n - s ∨ p ∈ g.cycleType := by
    rcases prime_dvd_centralizer hp g hpc with h | ⟨a, ha, hd⟩ | ⟨a, ha, hd⟩
    · exact Or.inl h
    · right
      have h1 := (Multiset.le_sum_of_mem ha).trans hsum
      obtain ⟨k, rfl⟩ := hd
      have h3 := h2 _ ha
      have : k = 1 := by
        rcases k with _ | _ | k
        · simp at h3
        · rfl
        · nlinarith
      simpa [this] using ha
    · have := count_bound _ h2 a ha
      omega
  rcases hcase with hY | hX
  · -- the element moves few points
    obtain ⟨t, ht, hst, htd⟩ := SS s n (by omega) (by omega)
    have ht2 : t ≠ 2 := by omega
    have hfc : (Nat.card (centralizer {g})).factorization t = ((n - s).factorial).factorization t := by
      rw [Equiv.Perm.nat_card_centralizer]
      have e1 : ¬ t ∣ g.cycleType.prod := by
        intro h
        obtain ⟨a, ha, hd⟩ := dvd_multiset_prod ht _ h
        have := Nat.le_of_dvd (by have := h2 a ha; omega) hd
        have := Multiset.le_sum_of_mem ha
        omega
      have e2 : ¬ t ∣ ∏ m ∈ g.cycleType.toFinset, (g.cycleType.count m).factorial := by
        intro h
        obtain ⟨a, ha, h⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp h
        have := ht.dvd_factorial.mp h
        have := count_bound _ h2 a (Multiset.mem_toFinset.mp ha)
        omega
      have z1 : g.cycleType.prod ≠ 0 := fun h => e1 (h ▸ dvd_zero _)
      have z2 : ∏ m ∈ g.cycleType.toFinset, (g.cycleType.count m).factorial ≠ 0 :=
        fun h => e2 (h ▸ dvd_zero _)
      rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) z1) z2,
        Nat.factorization_mul (Nat.factorial_ne_zero _) z1, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd e1, Nat.factorization_eq_zero_of_not_dvd e2]
      simp [hs]
    have hch : (n.choose s).factorization t = N.factorization t := by
      have h := hN t ht ht2
      have hc := Nat.choose_mul_factorial_mul_factorial hsum
      have hc' := congrArg (fun m => m.factorization t) hc
      have z : n.choose s ≠ 0 := (Nat.choose_pos hsum).ne'
      rw [Nat.factorization_mul (mul_ne_zero z (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        Nat.factorization_mul z (Nat.factorial_ne_zero _), Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (n := s.factorial)
          (fun h => by have := ht.dvd_factorial.mp h; omega)] at hc'
      omega
    have hpos : 0 < (n.choose s).factorization t :=
      ht.factorization_pos_of_dvd (Nat.choose_pos hsum).ne' htd
    have hle : t ^ (n.choose s).factorization t ≤ n := Nat.pow_factorization_choose_le (by omega)
    have h1 := hone t ht
    rw [← hch] at h1
    set v := (n.choose s).factorization t
    have h1t : 1 < t ^ v := Nat.one_lt_pow hpos.ne' ht.one_lt
    have hd : p ∣ t ^ v - 1 := (Nat.modEq_iff_dvd' h1t.le).mp h1.symm
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · rfl
      · have : p * (k + 1 + 1) = p * k + 2 * p := by ring
        have : 0 ≤ p * k := Nat.zero_le _
        omega
    subst hk1
    have o1 : Odd (t ^ v) := (ht.eq_two_or_odd'.resolve_left ht2).pow
    have o2 := hp.eq_two_or_odd'.resolve_left (by omega)
    obtain ⟨a, ha⟩ := o1; obtain ⟨b, hb⟩ := o2; omega
  · -- the element contains a cycle of length `p`
    obtain ⟨t, ht, htp, htg, ht3, htn⟩ : ∃ t : ℕ, t.Prime ∧ t ≠ p ∧ n - p < t ∧ n < 3 * t ∧ t ≤ n := by
      by_cases hgap : 3 * (n - p) < n
      · obtain ⟨t, ht, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 3) (by omega)
        exact ⟨t, ht, by omega, by omega, by omega, by omega⟩
      · obtain ⟨t, ht, h1, hd⟩ := SS (n - p) n (by omega) (by omega)
        refine ⟨t, ht, ?_, h1, by omega, ?_⟩
        · rintro rfl
          have hc := Nat.choose_mul_factorial_mul_factorial (n := n) (k := n - t) (by omega)
          have e : n - (n - t) = t := by omega
          rw [e] at hc
          have h4 : t * t ∣ n.factorial := by
            rw [← hc]
            exact mul_dvd_mul (hd.mul_right _) (ht.dvd_factorial.mpr le_rfl)
          have h5 := (ht.pow_dvd_iff_le_factorization (k := 2) (Nat.factorial_ne_zero n)).mp
            (by rwa [pow_two])
          rw [Nat.factorization_factorial ht (b := 2)
            (Nat.log_lt_of_lt_pow (by omega) (by nlinarith))] at h5
          simp at h5
          have : n / t < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        · by_contra hcon
          have h6 := ht.factorization_pos_of_dvd (Nat.choose_pos (n := n) (k := n - p) (by omega)).ne' hd
          rw [Nat.factorization_choose_eq_zero_of_lt (by omega)] at h6
          omega
    have ht2 : t ≠ 2 := by omega
    have hlt : t < p := lt_of_le_of_ne (hmax t ht htn) htp
    have hsp : g.cycleType.sum = p + (g.cycleType.erase p).sum := by
      conv_lhs => rw [← Multiset.cons_erase hX, Multiset.sum_cons]
    have hmem : ∀ a ∈ g.cycleType, a = p ∨ a ≤ n - p := by
      intro a ha
      by_cases hap : a = p
      · exact Or.inl hap
      · right
        have := Multiset.le_sum_of_mem ((Multiset.mem_erase_of_ne hap).mpr ha)
        omega
    have hnd : ¬ t ∣ Nat.card (centralizer {g}) := by
      intro h
      rcases prime_dvd_centralizer ht g h with h | ⟨a, ha, hd⟩ | ⟨a, ha, hd⟩
      · omega
      · rcases hmem a ha with rfl | h
        · exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp hd)
        · have := Nat.le_of_dvd (by have := h2 a ha; omega) hd
          omega
      · by_cases hap : a = p
        · subst hap
          have h3 := count_bound _ h2 a ha
          have h4 : Multiset.replicate (g.cycleType.count a) a ≤ g.cycleType :=
            Multiset.le_count_iff_replicate_le.mp le_rfl
          have h5 := sum_mono h4
          rw [Multiset.sum_replicate, smul_eq_mul] at h5
          have h6 := Nat.mul_le_mul_right a (ht.two_le.trans hd)
          omega
        · have h3 : (g.cycleType.erase p).count a = g.cycleType.count a :=
            Multiset.count_erase_of_ne hap _
          have h4 := count_bound (g.cycleType.erase p)
            (fun b hb => h2 b (Multiset.mem_of_mem_erase hb)) a ((Multiset.mem_erase_of_ne hap).mpr ha)
          omega
    have h := hN t ht ht2
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] at h
    have hpos : 0 < (n.factorial).factorization t :=
      ht.factorization_pos_of_dvd (Nat.factorial_ne_zero n) (ht.dvd_factorial.mpr htn)
    exact pow_ne_one_mod hp hp5 ht ht2 hlt (by omega) (h ▸ fact_fac ht ht2 ht3 hn) (hone t ht)

section coprime
variable {A D : Type} [Group A] [Finite A] [Group D] [Finite D] [MulDistribMulAction A D]
  {p t : ℕ} [Fact p.Prime] [Fact t.Prime]

theorem inv_sylow (hA : IsPGroup p A) (hD : ¬ p ∣ Nat.card D) :
    ∃ S : Sylow t D, ∀ a : A, ∀ x ∈ S, a • x ∈ S := by
  have h1 : ¬ p ∣ Nat.card (Sylow t D) := fun h =>
    hD (h.trans ((Sylow.card_dvd_index (default : Sylow t D)).trans (Subgroup.index_dvd_card _)))
  obtain ⟨S, hS⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow t D) h1
  refine ⟨S, fun a x hx => ?_⟩
  have h2 : a • S = S := hS a
  rw [← h2]
  exact Subgroup.smul_mem_pointwise_smul x a (S : Subgroup D) hx

theorem inv_sylow_ge (hA : IsPGroup p A) (hD : ¬ p ∣ Nat.card D) (T0 : Subgroup D)
    (h0 : IsPGroup t T0) (hi : ∀ a : A, ∀ x ∈ T0, a • x ∈ T0) :
    ∃ S : Subgroup D, T0 ≤ S ∧ Nat.card S = t ^ (Nat.card D).factorization t ∧
      ∀ a : A, ∀ x ∈ S, a • x ∈ S := by
  let F : Set (Subgroup D) := {T | T0 ≤ T ∧ IsPGroup t T ∧ ∀ a : A, ∀ x ∈ T, a • x ∈ T}
  obtain ⟨T, ⟨hT0, hTp, hTi⟩, hmax⟩ := (Set.toFinite F).exists_maximal ⟨T0, le_rfl, h0, hi⟩
  refine ⟨T, hT0, ?_, hTi⟩
  let N := normalizer (T : Set D)
  have hNi : ∀ a : A, ∀ x ∈ N, a • x ∈ N := by
    intro a x hx
    refine Subgroup.mem_normalizer_fintype (S := (T : Set D)) fun y hy => ?_
    have h1 := (Subgroup.mem_normalizer_iff.mp hx (a⁻¹ • y)).mp (hTi a⁻¹ y hy)
    have h2 := hTi a _ h1
    simpa [smul_mul', smul_inv'] using h2
  let _ : MulDistribMulAction A N :=
    { smul := fun a x => ⟨a • (x : D), hNi a x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul A (x : D))
      mul_smul := fun a b x => Subtype.ext (mul_smul a b (x : D))
      smul_mul := fun a x y => Subtype.ext (smul_mul' a (x : D) (y : D))
      smul_one := fun a => Subtype.ext (smul_one a) }
  have hN : ¬ p ∣ Nat.card N := fun h => hD (h.trans (Subgroup.card_subgroup_dvd_card N))
  obtain ⟨S, hS⟩ := inv_sylow (A := A) (t := t) hA hN
  have hle : T.subgroupOf N ≤ S := by
    have hn : (T.subgroupOf N).Normal := Subgroup.normal_in_normalizer
    have hp1 : IsPGroup t (T.subgroupOf N) := hTp.comap_subtype
    have := S.is_maximal' (IsPGroup.to_sup_of_normal_left hp1 S.2) le_sup_right
    exact le_sup_left.trans this.le
  have hSF : (S : Subgroup N).map N.subtype ∈ F := by
    have hTle : T ≤ (S : Subgroup N).map N.subtype := by
      intro x hx
      exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hle hx, rfl⟩
    refine ⟨hT0.trans hTle, S.2.map _, ?_⟩
    rintro a _ ⟨y, hy, rfl⟩
    exact ⟨a • y, hS a y hy, rfl⟩
  have hTle : T ≤ (S : Subgroup N).map N.subtype := by
    intro x hx
    exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hle hx, rfl⟩
  have heq : (S : Subgroup N).map N.subtype = T := le_antisymm (hmax hSF hTle) hTle
  have hc : Nat.card T = t ^ (Nat.card N).factorization t := by
    rw [← heq, Subgroup.card_map_of_injective N.subtype_injective, S.card_eq_multiplicity]
  have ht : t.Prime := Fact.out
  rw [hc]
  congr 1
  apply le_antisymm
  · exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      (Subgroup.card_subgroup_dvd_card N) t
  · by_contra! hlt
    have h1 : t ^ ((Nat.card N).factorization t + 1) ∣ Nat.card D :=
      (ht.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hlt
    have h2 := Sylow.prime_pow_dvd_card_normalizer h1 hc
    have h3 := (ht.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h2
    exact absurd h3 (by simp [N])

theorem coprime_mod (hA : IsPGroup p A) (hD : ¬ p ∣ Nat.card D) :
    t ^ (Nat.card D).factorization t ≡
      t ^ (Nat.card (FixedPoints.subgroup A D)).factorization t [MOD p] := by
  let C := FixedPoints.subgroup A D
  have hCm : ∀ x, x ∈ C ↔ ∀ a : A, a • x = x := fun x => Iff.rfl
  let P : Sylow t C := default
  obtain ⟨S, hPS, hS, hSi⟩ := inv_sylow_ge (t := t) hA hD ((P : Subgroup C).map C.subtype)
    (P.2.map _) (by
      rintro a _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, ((hCm _).mp y.2 a).symm⟩)
  let _ : MulDistribMulAction A S :=
    { smul := fun a x => ⟨a • (x : D), hSi a x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul A (x : D))
      mul_smul := fun a b x => Subtype.ext (mul_smul a b (x : D))
      smul_mul := fun a x y => Subtype.ext (smul_mul' a (x : D) (y : D))
      smul_one := fun a => Subtype.ext (smul_one a) }
  have h1 := hA.card_modEq_card_fixedPoints S
  rw [hS] at h1
  refine h1.trans (congrArg (· % p) ?_)
  have hSp : IsPGroup t S := IsPGroup.of_card hS
  have hle : S.subgroupOf C = P := by
    refine P.is_maximal' (hSp.comap_subtype) ?_
    intro x hx
    exact hPS ⟨x, hx, rfl⟩
  rw [← P.card_eq_multiplicity, ← hle]
  refine Nat.card_congr ⟨fun x => ⟨⟨(x : S), fun a => congrArg Subtype.val (x.2 a)⟩, (x : S).2⟩,
    fun x => ⟨⟨(x : C), x.2⟩, fun a => Subtype.ext ((x : C).2 a)⟩, fun _ => rfl, fun _ => rfl⟩
end coprime

theorem class_mul_centralizer {G : Type} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

theorem conj_in_coset {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (D : Subgroup G)
    [D.Normal] (hD : ¬ p ∣ Nat.card D) (u w : G) (hu : u ^ p = 1) (hw : w ^ p = 1)
    (huw : u * w⁻¹ ∈ D) : ∃ x ∈ D, u = x * w * x⁻¹ := by
  classical
  let _ := Fintype.ofFinite D
  have key : ∀ x ∈ D, u * x * w⁻¹ ∈ D := by
    intro x hx
    have : u * x * w⁻¹ = (u * x * u⁻¹) * (u * w⁻¹) := by group
    rw [this]
    exact D.mul_mem (Subgroup.Normal.conj_mem inferInstance x hx u) huw
  let f : D → D := fun x => ⟨u * x * w⁻¹, key x x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    have h1 : u * (x : G) * w⁻¹ = u * y * w⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  let σ : Equiv.Perm D := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ : ∀ k : ℕ, ∀ x : D, (((σ ^ k) x : D) : G) = u ^ k * x * (w ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      change u * (((σ ^ k) x : D) : G) * w⁻¹ = _
      rw [ih, pow_succ' u, pow_succ w]
      group
  have h1 : σ ^ p ^ 1 = 1 := by
    ext x
    rw [pow_one, hσ, hu, hw]
    simp
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := p) (n := 1)
    (by rwa [← Nat.card_eq_fintype_card]) h1
  refine ⟨x, x.2, ?_⟩
  have h2 : u * (x : G) * w⁻¹ = x := congrArg Subtype.val hx
  have h3 : u * (x : G) = x * w := by
    calc u * (x : G) = u * x * w⁻¹ * w := by group
      _ = x * w := by rw [h2]
  rw [← h3]; group

theorem class_parts {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (D : Subgroup G)
    [D.Normal] (hD : ¬ p ∣ Nat.card D) (w : G) (hw : w ^ p = 1)
    (hc : ∀ g : G, g * w * g⁻¹ * w⁻¹ ∈ D) {t : ℕ} (ht : t.Prime) :
    t ^ ((conjugatesOf w).ncard).factorization t ≡ 1 [MOD p] := by
  have _ : Fact t.Prime := ⟨ht⟩
  let C := centralizer {w}
  have hsup : ∀ g : G, ∃ x ∈ D, x⁻¹ * g ∈ C := by
    intro g
    obtain ⟨x, hx, h⟩ := conj_in_coset D hD (g * w * g⁻¹) w (by rw [conj_pow, hw]; simp) hw (hc g)
    refine ⟨x, hx, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have h1 : g * w = x * w * x⁻¹ * g := by rw [← h]; group
    calc x⁻¹ * g * w = x⁻¹ * (g * w) := by group
      _ = w * (x⁻¹ * g) := by rw [h1]; group
  let A := zpowers w
  have hA : IsPGroup p A := by
    rintro ⟨_, k, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (w ^ k) ^ p ^ 1 = 1
    rw [pow_one, ← zpow_natCast, zpow_comm, zpow_natCast, hw, one_zpow]
  let _ : MulDistribMulAction A D :=
    MulDistribMulAction.compHom D ((MulAut.conjNormal (H := D)).comp A.subtype)
  have hsm : ∀ (a : A) (x : D), ((a • x : D) : G) = (a : G) * x * (a : G)⁻¹ := fun a x => rfl
  have hmod := coprime_mod (t := t) hA hD
  have hfix : Nat.card (FixedPoints.subgroup A D) = Nat.card (C.subgroupOf D) := by
    congr 2
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      have h1 := congrArg Subtype.val (h ⟨w, mem_zpowers w⟩)
      rw [hsm] at h1
      have h1 : w * (x : G) * w⁻¹ = x := h1
      nth_rewrite 1 [← h1]
      group
    · rintro h ⟨_, k, rfl⟩
      apply Subtype.ext
      rw [hsm]
      have h1 : Commute (w ^ k) (x : G) := (show Commute (x : G) w from h).symm.zpow_left k
      change w ^ k * (x : G) * (w ^ k)⁻¹ = x
      rw [h1.eq]; group
  rw [hfix] at hmod
  have hidx : (conjugatesOf w).ncard * Nat.card (C.subgroupOf D) = Nat.card D := by
    have e1 : (conjugatesOf w).ncard = C.index := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
      rw [class_mul_centralizer, Subgroup.index_mul_card]
    have e2 : C.index = (C.subgroupOf D).index := by
      symm
      let φ : D ⧸ C.subgroupOf D → G ⧸ C := Quotient.map' (fun x : D => (x : G)) (by
        intro a b h
        rw [QuotientGroup.leftRel_apply] at h ⊢
        exact h)
      refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
      · intro a b
        refine Quotient.inductionOn₂' a b fun a b h => ?_
        apply QuotientGroup.eq.mpr
        exact (QuotientGroup.eq (s := C) (a := (a : G)) (b := (b : G))).mp h
      · intro b
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
        obtain ⟨x, hx, h⟩ := hsup g
        exact ⟨((⟨x, hx⟩ : D) : D ⧸ C.subgroupOf D), QuotientGroup.eq.mpr h⟩
    rw [e1, e2, Subgroup.index_mul_card]
  have hN0 : (conjugatesOf w).ncard ≠ 0 := by
    intro h
    rw [h, zero_mul] at hidx
    exact Nat.card_pos.ne hidx
  rw [← hidx, Nat.factorization_mul hN0 Nat.card_pos.ne', Finsupp.add_apply, pow_add] at hmod
  have hpp : p.Prime := Fact.out
  by_cases htp : t = p
  · subst htp
    have : ((conjugatesOf w).ncard).factorization t = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hD (hidx ▸ h.mul_right _)
    rw [this, pow_zero]
  · refine Nat.ModEq.cancel_right_of_coprime (c := t ^ (Nat.card (C.subgroupOf D)).factorization t)
      ?_ (by rwa [one_mul])
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp ht).mpr (Ne.symm htp))

/-- lifting an element of order `p` -/
theorem lift_order {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (D : Subgroup G)
    [D.Normal] (hD : ¬ p ∣ Nat.card D) (y : G ⧸ D) (hy : orderOf y = p) :
    ∃ w : G, w ^ p = 1 ∧ (w : G ⧸ D) = y := by
  have hpp : p.Prime := Fact.out
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hcop : Nat.Coprime (Nat.card D) p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hD).symm
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hpp.one_lt
  refine ⟨g ^ (Nat.card D * m), ?_, ?_⟩
  · have h1 : g ^ p ∈ D := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hy, pow_orderOf_eq_one]
    have h2 : (g ^ p) ^ Nat.card D = 1 := by
      have := pow_card_eq_one' (x := (⟨g ^ p, h1⟩ : D))
      exact congrArg Subtype.val this
    rw [← pow_mul, show Nat.card D * m * p = p * Nat.card D * m by ring, pow_mul, pow_mul, h2, one_pow]
  · rw [QuotientGroup.mk_pow, ← pow_mod_orderOf, hy, hm, pow_one]

theorem exists_min {G : Type} [Group G] [Finite G] (N : Subgroup G) (hN : N.Normal) (h : N ≠ ⊥) :
    ∃ X : Subgroup G, X.Normal ∧ X ≠ ⊥ ∧ X ≤ N ∧
      ∀ Y : Subgroup G, Y.Normal → Y ≤ X → Y = ⊥ ∨ Y = X := by
  let F : Set (Subgroup G) := {X | X.Normal ∧ X ≠ ⊥ ∧ X ≤ N}
  obtain ⟨X, ⟨h1, h2, h3⟩, hm⟩ := (Set.toFinite F).exists_minimal ⟨N, hN, h, le_rfl⟩
  refine ⟨X, h1, h2, h3, fun Y hY hle => ?_⟩
  by_cases hb : Y = ⊥
  · exact Or.inl hb
  · exact Or.inr (le_antisymm hle (hm ⟨hY, hb, hle.trans h3⟩ hle))

theorem relIdx_dvd {G : Type} [Group G] [Finite G] (C V : Subgroup G) [V.Normal] :
    C.relIndex V ∣ C.index := by
  have h1 : V.relIndex (C ⊔ V) = V.relIndex C := by rw [sup_comm]; exact Subgroup.relIndex_sup_left _ _ 
  have a1 : Nat.card (V.subgroupOf C) = Nat.card (C.subgroupOf V) := by
    rw [← Subgroup.card_map_of_injective C.subtype_injective,
      ← Subgroup.card_map_of_injective V.subtype_injective, Subgroup.subgroupOf_map_subtype,
      Subgroup.subgroupOf_map_subtype, inf_comm]
  have a2 : V.relIndex C * Nat.card (V.subgroupOf C) = Nat.card C := (V.subgroupOf C).index_mul_card
  have a3 : C.relIndex V * Nat.card (C.subgroupOf V) = Nat.card V := (C.subgroupOf V).index_mul_card
  have a4 : V.relIndex (C ⊔ V) * Nat.card V = Nat.card (C ⊔ V : Subgroup G) := by
    rw [← (V.subgroupOf (C ⊔ V)).index_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : V ≤ C ⊔ V)).toEquiv]
    rfl
  have a5 : C.relIndex (C ⊔ V) * Nat.card C = Nat.card (C ⊔ V : Subgroup G) := by
    rw [← (C.subgroupOf (C ⊔ V)).index_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : C ≤ C ⊔ V)).toEquiv]
    rfl
  have h2 : C.relIndex V = C.relIndex (C ⊔ V) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
    rw [a5, ← a4, h1, ← a2, ← a3, a1]; ring
  rw [h2]
  exact Dvd.intro _ (Subgroup.relIndex_mul_index (le_sup_left : C ≤ C ⊔ V))

theorem relIdx_dvd' {G : Type} [Group G] [Finite G] (C V M : Subgroup G) [V.Normal] (h : V ≤ M) :
    C.relIndex V ∣ C.relIndex M := by
  have := relIdx_dvd (C.subgroupOf M) (V.subgroupOf M)
  rwa [Subgroup.relIndex_subgroupOf h] at this

/-- a minimal normal subgroup on which each element moves little has order `p` or is central -/
theorem min_order {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (X : Subgroup G) [hX : X.Normal] (hne : X ≠ ⊥)
    (hmin : ∀ Y : Subgroup G, Y.Normal → Y ≤ X → Y = ⊥ ∨ Y = X)
    (hcomm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x)
    (hcl : ∀ h : G, (centralizer {h}).relIndex X ∣ p) :
    X ≤ center G ∨ Nat.card X = p := by
  by_cases hc : X ≤ center G
  · exact Or.inl hc
  right
  obtain ⟨x0, hx0, hx0c⟩ := SetLike.not_le_iff_exists.mp hc
  rw [Subgroup.mem_center_iff] at hx0c
  push Not at hx0c
  obtain ⟨h0, hh0⟩ := hx0c
  let δ : G → (X →* G) := fun h =>
    { toFun := fun x => h * x * h⁻¹ * (x : G)⁻¹
      map_one' := by simp
      map_mul' := by
        intro x y
        have h1 := hcomm _ (hX.conj_mem _ y.2 h) _ (X.inv_mem x.2)
        change h * (x * y : G) * h⁻¹ * (x * y : G)⁻¹ = _
        calc h * (x * y : G) * h⁻¹ * (x * y : G)⁻¹
            = h * x * h⁻¹ * ((h * y * h⁻¹) * ((y : G)⁻¹ * (x : G)⁻¹)) := by group
          _ = h * x * h⁻¹ * ((h * y * h⁻¹) * ((x : G)⁻¹ * (y : G)⁻¹)) := by
              rw [hcomm _ (X.inv_mem x.2) _ (X.inv_mem y.2)]
          _ = h * x * h⁻¹ * (((h * y * h⁻¹) * (x : G)⁻¹) * (y : G)⁻¹) := by group
          _ = _ := by rw [h1]; group }
  have hδ : ∀ h (x : X), δ h x = h * x * h⁻¹ * (x : G)⁻¹ := fun _ _ => rfl
  have hδX : ∀ h (x : X), δ h x ∈ X := fun h x => X.mul_mem (hX.conj_mem _ x.2 h) (X.inv_mem x.2)
  have hker : ∀ h, (δ h).ker = (centralizer {h}).subgroupOf X := by
    intro h
    ext x
    rw [MonoidHom.mem_ker, hδ, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact eq_comm
  have hcard : ∀ h, Nat.card (δ h).range ∣ p := by
    intro h
    rw [← Subgroup.index_ker, hker]
    exact hcl h
  let L := (δ h0).range
  have hLp : Nat.card L = p := by
    refine ((Nat.dvd_prime hp).mp (hcard h0)).resolve_left fun h => ?_
    have h1 := Subgroup.card_eq_one.mp h
    have h2 : δ h0 ⟨x0, hx0⟩ ∈ (δ h0).range := ⟨_, rfl⟩
    rw [h1, Subgroup.mem_bot, hδ, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact hh0 h2
  let K := X ⊓ centralizer {h0}
  have hLX : L ≤ X := by rintro _ ⟨x, rfl⟩; exact hδX _ _
  have hdich : ∀ g : G, (∀ l ∈ L, g * l * g⁻¹ ∈ L) ∨ (∀ k ∈ K, g * k * g⁻¹ ∈ K) := by
    intro g
    by_contra! hcon
    obtain ⟨⟨l, hl, hl'⟩, k, hk, hk'⟩ := hcon
    let h1 := g * h0 * g⁻¹
    have hmul : ∀ x : X, δ (h0 * h1) x =
        δ h0 ⟨h1 * x * h1⁻¹, hX.conj_mem _ x.2 h1⟩ * δ h1 x := by
      intro x
      rw [hδ, hδ, hδ]
      group
    let y : X := ⟨g * k * g⁻¹, hX.conj_mem _ hk.1 g⟩
    have hkc : k * h0 = h0 * k := Subgroup.mem_centralizer_singleton_iff.mp hk.2
    have hy1 : h1 * (y : G) * h1⁻¹ = y := by
      have : h1 * (y : G) * h1⁻¹ = g * (h0 * k * h0⁻¹) * g⁻¹ := by simp only [h1, y]; group
      rw [this, ← hkc]; simp only [y]; group
    have hy2 : δ (h0 * h1) y = δ h0 y := by
      have e1 : (⟨h1 * y * h1⁻¹, hX.conj_mem _ y.2 h1⟩ : X) = y := Subtype.ext hy1
      have e2 : δ h1 y = 1 := by rw [hδ, hy1, mul_inv_cancel]
      rw [hmul, e1, e2, mul_one]
    have hy3 : δ h0 y ≠ 1 := by
      intro h
      rw [hδ, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      exact hk' ⟨y.2, Subgroup.mem_centralizer_singleton_iff.mpr h.symm⟩
    have hRL : (δ (h0 * h1)).range ≤ L := by
      have hR : Nat.card (δ (h0 * h1)).range = p := by
        refine ((Nat.dvd_prime hp).mp (hcard _)).resolve_left fun h => ?_
        have h2 : δ (h0 * h1) y ∈ (δ (h0 * h1)).range := ⟨_, rfl⟩
        rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot, hy2] at h2
        exact hy3 h2
      have e : (δ (h0 * h1)).range ⊓ L = (δ (h0 * h1)).range := by
        refine Subgroup.eq_of_le_of_card_ge inf_le_left ?_
        rw [hR]
        have hd : Nat.card ((δ (h0 * h1)).range ⊓ L : Subgroup G) ∣ p :=
          hR ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · exfalso
          have h2 : δ h0 y ∈ ((δ (h0 * h1)).range ⊓ L : Subgroup G) := ⟨⟨y, hy2⟩, ⟨y, rfl⟩⟩
          rw [Subgroup.card_eq_one.mp h, Subgroup.mem_bot] at h2
          exact hy3 h2
        · exact h.ge
      exact inf_eq_left.mp e
    obtain ⟨a, rfl⟩ := hl
    apply hl'
    let b : X := ⟨g * a * g⁻¹, hX.conj_mem _ a.2 g⟩
    have e1 : g * δ h0 a * g⁻¹ = δ h1 b := by
      rw [hδ, hδ]; simp only [h1, b]; group
    have e2 := hmul b
    rw [e1, show δ h1 b = (δ h0 ⟨h1 * b * h1⁻¹, hX.conj_mem _ b.2 h1⟩)⁻¹ * δ (h0 * h1) b by
      rw [e2]; group]
    exact L.mul_mem (L.inv_mem ⟨_, rfl⟩) (hRL ⟨_, rfl⟩)
  have hor : (∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) ∨ (∀ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) := by
    let NL := normalizer (L : Set G)
    let NK := normalizer (K : Set G)
    have hd : ∀ g, g ∈ NL ∨ g ∈ NK := fun g => (hdich g).imp
      (fun h => Subgroup.mem_normalizer_fintype (S := (L : Set G)) h)
      (fun h => Subgroup.mem_normalizer_fintype (S := (K : Set G)) h)
    by_cases hL : ∀ g, g ∈ NL
    · exact Or.inl fun g l hl => (Subgroup.mem_normalizer_iff.mp (hL g) l).mp hl
    · right
      push Not at hL
      obtain ⟨a, ha⟩ := hL
      have haK := (hd a).resolve_left ha
      intro g k hk
      have hg : g ∈ NK := by
        by_contra hg
        have hgL := (hd g).resolve_right hg
        rcases hd (a * g) with h | h
        · exact ha ((Subgroup.mul_mem_cancel_right _ hgL).mp h)
        · exact hg ((Subgroup.mul_mem_cancel_left _ haK).mp h)
      exact (Subgroup.mem_normalizer_iff.mp hg k).mp hk
  rcases hor with h | h
  · rcases hmin L ⟨fun n hn g => h g n hn⟩ hLX with h1 | h1
    · rw [h1, Subgroup.card_bot] at hLp
      exact absurd hLp hp.one_lt.ne
    · rw [← h1]; exact hLp
  · rcases hmin K ⟨fun n hn g => h g n hn⟩ inf_le_left with h1 | h1
    · have h2 := hcl h0
      rw [← Subgroup.inf_relIndex_right, inf_comm, show X ⊓ centralizer {h0} = ⊥ from h1,
        Subgroup.relIndex_bot_left] at h2
      refine ((Nat.dvd_prime hp).mp h2).resolve_left fun h3 => hne (Subgroup.card_eq_one.mp h3)
    · have h2 : x0 ∈ K := h1 ▸ hx0
      exact absurd (Subgroup.mem_centralizer_singleton_iff.mp h2.2).symm hh0

/-- a central subgroup of order `p` with quotient of order prime to `p` splits off -/
theorem split_off {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (L V : Subgroup G) [hV : V.Normal] [hL : L.Normal] (hLp : Nat.card L = p) (hLV : L ≤ V)
    (hcen : ∀ l ∈ L, ∀ v ∈ V, l * v = v * l) (hidx : ¬ p ∣ L.relIndex V) (hne : ¬ V ≤ L) :
    ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ ¬ p ∣ Nat.card K := by
  have _ : Fact p.Prime := ⟨hp⟩
  let Z := center V
  let m := L.relIndex V
  have hLZ : L.subgroupOf V ≤ Z := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro v
    exact Subtype.ext (hcen x hx v v.2).symm
  have hk : ¬ p ∣ Z.index := fun h => hidx (h.trans (Subgroup.index_dvd_of_le hLZ))
  let k := Z.index
  have hkm : ¬ p ∣ k * m := fun h => (hp.dvd_mul.mp h).elim hk hidx
  have hmul : ∀ a b : V, (a * b) ^ (k * m) = a ^ (k * m) * b ^ (k * m) := by
    intro a b
    have h1 : (a * b) ^ k = a ^ k * b ^ k := by
      have := congrArg Subtype.val (map_mul (MonoidHom.transferCenterPow V) a b)
      rw [Subgroup.coe_mul, MonoidHom.transferCenterPow_apply, MonoidHom.transferCenterPow_apply,
        MonoidHom.transferCenterPow_apply] at this
      exact this
    have h2 : Commute (a ^ k) (b ^ k) := by
      have h3 : b ^ k ∈ Z := by
        have := (MonoidHom.transferCenterPow V b).2
        rwa [MonoidHom.transferCenterPow_apply] at this
      exact Subgroup.mem_center_iff.mp h3 (a ^ k)
    rw [pow_mul, h1, h2.mul_pow, ← pow_mul, ← pow_mul]
  have hmul' : ∀ a ∈ V, ∀ b ∈ V, (a * b) ^ (k * m) = a ^ (k * m) * b ^ (k * m) :=
    fun a ha b hb => congrArg Subtype.val (hmul ⟨a, ha⟩ ⟨b, hb⟩)
  let K : Subgroup G :=
    { carrier := {x | x ∈ V ∧ x ^ (k * m) = 1}
      one_mem' := ⟨V.one_mem, one_pow _⟩
      mul_mem' := fun {a b} ha hb => ⟨V.mul_mem ha.1 hb.1, by
        rw [hmul' a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  refine ⟨K, ⟨fun x hx g => ⟨hV.conj_mem x hx.1 g, by rw [conj_pow, hx.2]; simp⟩⟩, ?_, ?_⟩
  · intro hbot
    apply hne
    let f : V →* V := ⟨⟨fun x => x ^ (k * m), one_pow _⟩, hmul⟩
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro a ha
      have : (a : G) ∈ K := ⟨a.2, congrArg Subtype.val ha⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact Subtype.ext this
    have hr : ∀ x, f x ∈ L.subgroupOf V := by
      intro x
      change x ^ (k * m) ∈ _
      rw [mul_comm k m, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.pow_index_mem (L.subgroupOf V) x) _
    have hsurj := Finite.injective_iff_surjective.mp hinj
    intro v hv
    obtain ⟨x, hx⟩ := hsurj ⟨v, hv⟩
    have := hr x
    rw [hx] at this
    exact this
  · intro hd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hd
    apply hkm
    rw [← hy]
    apply orderOf_dvd_of_pow_eq_one
    exact Subtype.ext y.2.2

theorem class_eq_index {G : Type} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard = (Subgroup.centralizer {x}).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.centralizer {x}))
  rw [class_mul_centralizer, Subgroup.index_mul_card]

theorem quot_index_dvd {G : Type} [Group G] [Finite G] (D : Subgroup G) [D.Normal] (x : G) :
    (centralizer {(x : G ⧸ D)}).index ∣ (centralizer {x}).index := by
  rw [← (Subgroup.centralizer {(x : G ⧸ D)}).index_comap_of_surjective
    (QuotientGroup.mk'_surjective D)]
  apply Subgroup.index_dvd_of_le
  intro a ha
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact congrArg (QuotientGroup.mk' D) (Subgroup.mem_centralizer_singleton_iff.mp ha)

theorem alt_factor {n : ℕ} (hn : 8 ≤ n) (x : alternatingGroup (Fin n)) (t : ℕ) (ht : t.Prime)
    (ht2 : t ≠ 2) : ((conjugatesOf x).ncard).factorization t +
      (Nat.card (centralizer {(x : Equiv.Perm (Fin n))})).factorization t =
        (n.factorial).factorization t := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let A := alternatingGroup (Fin n)
  let C := centralizer {(x : Equiv.Perm (Fin n))}
  have h1 := class_mul_centralizer x
  have h2 : Nat.card (alternatingGroup (Fin n)) * 2 = n.factorial := by
    have h := A.card_mul_index
    rw [Nat.card_perm, Nat.card_fin, alternatingGroup.index_eq_two] at h
    exact h
  have h3 : A.relIndex C * Nat.card (A.subgroupOf C) = Nat.card C := (A.subgroupOf C).index_mul_card
  have h4 : A.relIndex C ∣ 2 := by
    have := A.relIndex_dvd_index_of_normal C
    rwa [alternatingGroup.index_eq_two] at this
  have h5 : Nat.card (A.subgroupOf C) = Nat.card (centralizer {x}) := by
    refine Nat.card_congr ⟨fun y => ⟨⟨(y : C), y.2⟩, ?_⟩, fun y => ⟨⟨((y : A) : Equiv.Perm (Fin n)), ?_⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (y : C).2))
    · exact Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.2))
    · exact (y : A).2
  have ht' : ∀ m : ℕ, m ∣ 2 → m.factorization t = 0 := fun m hm =>
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (h.trans hm))
  have hN0 : (conjugatesOf x).ncard ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact Nat.card_pos.ne h1
  have hi0 : A.relIndex C ≠ 0 := by
    intro h; rw [h, zero_mul] at h3; exact Nat.card_pos.ne h3
  rw [← h2, ← h1, ← h3, h5, Nat.factorization_mul (mul_ne_zero hN0 Nat.card_pos.ne') two_ne_zero,
    Nat.factorization_mul hN0 Nat.card_pos.ne', Nat.factorization_mul hi0 Nat.card_pos.ne']
  simp only [Finsupp.add_apply]
  rw [ht' _ h4, ht' 2 dvd_rfl]
  omega

/-- If every element of the coset `h W` centralizes a Sylow `p`-subgroup of the normal subgroup
`W`, then a Sylow normalizer in `W` centralizes the Sylow subgroup. -/
theorem coset_count {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G] (W : Subgroup G)
    [hW : W.Normal] (h : G) (hall : ∀ w ∈ W, ¬ p ∣ (centralizer {h * w}).relIndex W)
    (P : Sylow p W) : normalizer (P : Set W) ≤ centralizer (P : Set W) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  -- each element of the coset commutes with a conjugate of `P`
  have hex : ∀ w : W, ∃ u : W, ∀ x ∈ P, ((u : G)⁻¹ * (h * w) * u) * (x : W) =
      (x : W) * ((u : G)⁻¹ * (h * w) * u) := by
    intro w
    let C := (centralizer {h * (w : G)}).subgroupOf W
    have hC : ¬ p ∣ C.index := hall w w.2
    let Q0 : Sylow p C := default
    have hQcard : Nat.card ((Q0 : Subgroup C).map C.subtype) = p ^ (Nat.card W).factorization p := by
      rw [Subgroup.card_map_of_injective C.subtype_injective, Q0.card_eq_multiplicity,
        ← C.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' C.index_ne_zero_of_finite,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hC, add_zero]
    let Q : Sylow p W := Sylow.ofCard _ hQcard
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq W P Q
    refine ⟨u, fun x hx => ?_⟩
    have h1 : u * x * u⁻¹ ∈ Q := by
      rw [← hu]
      exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj u) (P : Subgroup W) hx
    have h2 : u * x * u⁻¹ ∈ (Q0 : Subgroup C).map C.subtype := h1
    obtain ⟨c, -, hc⟩ := h2
    have h3 : ((c : W) : G) * (h * w) = (h * w) * ((c : W) : G) :=
      Subgroup.mem_centralizer_singleton_iff.mp c.2
    have h4 : ((c : W) : G) = u * x * (u : G)⁻¹ := congrArg Subtype.val hc
    rw [h4] at h3
    calc ((u : G)⁻¹ * (h * w) * u) * (x : W)
        = (u : G)⁻¹ * ((h * w) * (u * x * (u : G)⁻¹)) * u := by group
      _ = (u : G)⁻¹ * ((u * x * (u : G)⁻¹) * (h * w)) * u := by rw [h3]
      _ = _ := by group
  choose u hu using hex
  let N := normalizer (P : Set W)
  let C := centralizer (P : Set W)
  let e : W → G := fun w => (u w : G)⁻¹ * (h * w) * u w
  have he : ∀ w, ∀ x ∈ P, e w * (x : W) = (x : W) * e w := hu
  have hh : ∀ (w : W) (n : W), (e 1)⁻¹ * (n * e w * (n : G)⁻¹) ∈ W := by
    intro w n
    apply (QuotientGroup.eq_one_iff _).mp
    have k : ∀ v : W, ((v : G) : G ⧸ W) = 1 := fun v => (QuotientGroup.eq_one_iff _).mpr v.2
    simp only [e, QuotientGroup.mk_mul, QuotientGroup.mk_inv, k]
    simp
  have hen : ∀ (w : W) (n : N), ∀ x ∈ P, ((n : W) * e w * ((n : W) : G)⁻¹) * (x : W) =
      (x : W) * ((n : W) * e w * ((n : W) : G)⁻¹) := by
    intro w n x hx
    have h1 : (n : W)⁻¹ * x * (n : W) ∈ P := by
      have := (Subgroup.mem_normalizer_iff.mp (N.inv_mem n.2) x).mp hx
      rw [inv_inv] at this
      exact this
    have h2 := he w _ h1
    push_cast at h2
    calc ((n : W) * e w * ((n : W) : G)⁻¹) * (x : W)
        = (n : W) * (e w * (((n : W) : G)⁻¹ * x * (n : W))) * ((n : W) : G)⁻¹ := by group
      _ = _ := by rw [h2]; group
  have hc : ∀ (w : W) (n : N), (⟨_, hh w n⟩ : W) ∈ C := by
    intro w n
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    apply Subtype.ext
    have h1 := hen w n x hx
    have h2 := he 1 x hx
    change (x : G) * ((e 1)⁻¹ * ((n : W) * e w * ((n : W) : G)⁻¹)) =
      ((e 1)⁻¹ * ((n : W) * e w * ((n : W) : G)⁻¹)) * x
    calc (x : G) * ((e 1)⁻¹ * ((n : W) * e w * ((n : W) : G)⁻¹))
        = (e 1)⁻¹ * (e 1 * x) * (e 1)⁻¹ * ((n : W) * e w * ((n : W) : G)⁻¹) := by group
      _ = (e 1)⁻¹ * ((x : G) * ((n : W) * e w * ((n : W) : G)⁻¹)) := by rw [h2]; group
      _ = _ := by rw [← h1]; group
  let F : W × N → W × C := fun a => (u a.1 * (a.2 : W)⁻¹, ⟨_, hc a.1 a.2⟩)
  have hF : Function.Injective F := by
    rintro ⟨w, n⟩ ⟨w', n'⟩ hab
    have h1 : u w * (n : W)⁻¹ = u w' * (n' : W)⁻¹ := congrArg Prod.fst hab
    have h1' : (u w : G) * ((n : W) : G)⁻¹ = u w' * ((n' : W) : G)⁻¹ := congrArg Subtype.val h1
    have h2 : (e 1)⁻¹ * ((n : W) * e w * ((n : W) : G)⁻¹) =
        (e 1)⁻¹ * ((n' : W) * e w' * ((n' : W) : G)⁻¹) :=
      congrArg (fun z : W × C => (((z.2 : W) : G))) hab
    have h3 := mul_left_cancel h2
    have h4 : ∀ (v : W) (m : N), h * (v : G) = ((u v : G) * ((m : W) : G)⁻¹) *
        ((m : W) * e v * ((m : W) : G)⁻¹) * ((u v : G) * ((m : W) : G)⁻¹)⁻¹ := by
      intro v m; simp only [e]; group
    have h5 : h * (w : G) = h * w' := by rw [h4 w n, h4 w' n', h1', h3]
    have h6 : w = w' := Subtype.ext (mul_left_cancel h5)
    subst h6
    have h7 : n = n' := Subtype.ext (inv_injective (mul_left_cancel h1))
    rw [h7]
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_prod] at hcard
  have hle : Nat.card N ≤ Nat.card C := Nat.le_of_mul_le_mul_left hcard Nat.card_pos
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  exact (Subgroup.eq_of_le_of_card_ge hCN hle).ge

/-- In a nonabelian minimal normal subgroup `W` of order divisible by `p`, each coset `h W`
has an element whose `W`-class has size divisible by `p`. -/
theorem coset_class {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G] (W : Subgroup G)
    [hW : W.Normal] (hmin : ∀ Y : Subgroup G, Y.Normal → Y ≤ W → Y = ⊥ ∨ Y = W)
    (hna : ¬ ∀ x ∈ W, ∀ y ∈ W, x * y = y * x) (hd : p ∣ Nat.card W) (h : G) :
    ∃ w ∈ W, p ∣ (centralizer {h * w}).relIndex W := by
  have _ : Fact p.Prime := ⟨hp⟩
  by_contra! hall
  let P : Sylow p W := default
  have hP := coset_count hp W h hall P
  let τ := MonoidHom.transferSylow P hP
  let K := τ.ker
  have hKp : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P hP
  have hKmem : ∀ x : W, ¬ p ∣ orderOf x → x ∈ K := by
    intro x hx
    rw [MonoidHom.mem_ker]
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp P.2) (τ x)
    have h1 : orderOf (τ x) ∣ orderOf x := orderOf_map_dvd τ x
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, orderOf_eq_one_iff] at hk; exact hk
    · exact absurd ((dvd_pow_self p h0.ne').trans (hk ▸ h1)) hx
  have hKn : (K.map W.subtype).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨⟨g * x * g⁻¹, hW.conj_mem _ x.2 g⟩, hKmem _ ?_, rfl⟩
    intro hdv
    apply hKp
    refine hdv.trans ?_
    have h1 : orderOf (⟨g * x * g⁻¹, hW.conj_mem _ x.2 g⟩ : W) = orderOf (⟨x, hx⟩ : K) := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe (⟨x, hx⟩ : K), ← Subgroup.orderOf_coe x]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (x : G)
    rw [h1]
    exact orderOf_dvd_natCard _
  rcases hmin _ hKn (Subgroup.map_subtype_le K) with h1 | h1
  · apply hna
    have h2 : K = ⊥ := (Subgroup.map_eq_bot_iff_of_injective K W.subtype_injective).mp h1
    have h3 : (P : Subgroup W) = ⊤ := by
      have h4 := MonoidHom.ker_transferSylow_isComplement' P hP
      change K.IsComplement' P at h4
      rw [h2] at h4
      exact Subgroup.isComplement'_bot_left.mp h4
    intro x hx y hy
    have hy' : (⟨y, hy⟩ : W) ∈ centralizer (P : Set W) := by
      apply hP
      apply Subgroup.le_normalizer
      rw [h3]; exact Subgroup.mem_top _
    have hx' : (⟨x, hx⟩ : W) ∈ (P : Subgroup W) := by rw [h3]; exact Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy' _ hx')
  · apply hKp
    rwa [← Subgroup.card_map_of_injective W.subtype_injective, h1]

theorem two_step {p : ℕ} {G : Type} [Group G] [Finite G] (C B L X : Subgroup G) [L.Normal]
    [X.Normal] (hCB : C ≤ B) (hLB : L ≤ B) (h1 : p ∣ C.relIndex L) (h2 : p ∣ B.relIndex X) :
    p ^ 2 ∣ C.index := by
  rw [← Subgroup.relIndex_mul_index hCB, pow_two]
  exact mul_dvd_mul (h1.trans (relIdx_dvd' C L B hLB)) (h2.trans (relIdx_dvd B X))

/-- class sizes in a product of two commuting normal subgroups -/
theorem prod_class {p : ℕ} {G : Type} [Group G] [Finite G] (L X : Subgroup G) [hL : L.Normal]
    [hX : X.Normal] (hLX : L ⊓ X = ⊥) (a c : G) (ha : a ∈ L) (hc : c ∈ X)
    (h1 : p ∣ (centralizer {a}).relIndex L) (h2 : p ∣ (centralizer {c}).relIndex X) :
    p ^ 2 ∣ (centralizer {a * c}).index := by
  have hcomm : ∀ l ∈ L, ∀ x ∈ X, l * x = x * l := by
    intro l hl x hx
    have h3 : l * x * l⁻¹ * x⁻¹ ∈ L ⊓ X := by
      refine ⟨?_, X.mul_mem (hX.conj_mem x hx l) (X.inv_mem hx)⟩
      have : l * x * l⁻¹ * x⁻¹ = l * (x * l⁻¹ * x⁻¹) := by group
      rw [this]; exact L.mul_mem hl (hL.conj_mem _ (L.inv_mem hl) x)
    rw [hLX, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
    exact h3
  let π := QuotientGroup.mk' L
  let B := (centralizer {π (a * c)}).comap π
  have hπa : π (a * c) = π c := by
    rw [map_mul, show π a = 1 from (QuotientGroup.eq_one_iff a).mpr ha, one_mul]
  refine two_step _ B L X ?_ ?_ ?_ ?_
  · intro g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg π (Subgroup.mem_centralizer_singleton_iff.mp hg)
  · intro l hl
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [show π l = 1 from (QuotientGroup.eq_one_iff l).mpr hl, one_mul, mul_one]
  · have : (centralizer {a * c}).relIndex L = (centralizer {a}).relIndex L := by
      rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (centralizer {a})]
      congr 1
      ext l
      simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, and_congr_left_iff]
      intro hl
      have h3 := hcomm l hl c hc
      constructor
      · intro h
        apply mul_right_cancel (b := c)
        calc l * a * c = l * (a * c) := by group
          _ = a * (c * l) := by rw [h]; group
          _ = a * l * c := by rw [← h3]; group
      · intro h
        calc l * (a * c) = (l * a) * c := by group
          _ = a * (l * c) := by rw [h]; group
          _ = a * c * l := by rw [h3]; group
    rw [this]; exact h1
  · refine h2.trans ?_
    rw [← Subgroup.inf_relIndex_right B, ← Subgroup.inf_relIndex_right (centralizer {c})]
    apply Subgroup.relIndex_dvd_of_le_left
    rintro x ⟨hxB, hxX⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, hxX⟩
    have h3 : π x * π (a * c) = π (a * c) * π x := Subgroup.mem_centralizer_singleton_iff.mp hxB
    rw [hπa] at h3
    have h4 : x * c * x⁻¹ * c⁻¹ ∈ L ⊓ X := by
      refine ⟨(QuotientGroup.eq_one_iff _).mp ?_, X.mul_mem (hX.conj_mem c hc x) (X.inv_mem hc)⟩
      change π (x * c * x⁻¹ * c⁻¹) = 1
      rw [map_mul, map_mul, map_mul, h3, map_inv, map_inv]; group
    rw [hLX, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
    exact h4

/-- a normal `p'`-subgroup of a normal subgroup is trivial when `G` has no normal
`p'`-subgroup -/
theorem no_pprime {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hO : ∀ D : Subgroup G, D.Normal → ¬ p ∣ Nat.card D → D = ⊥) (L : Subgroup G) [hL : L.Normal]
    (K : Subgroup L) (hK : K.Normal) (hKp : ¬ p ∣ Nat.card K) : K = ⊥ := by
  let F : Set (Subgroup L) := {Y | Y.Normal ∧ ¬ p ∣ Nat.card Y}
  obtain ⟨Y, hKY, ⟨hYn, hYp⟩, hYm⟩ := (Set.toFinite F).exists_le_maximal (show K ∈ F from ⟨hK, hKp⟩)
  have hup : ∀ Z : Subgroup L, Z.Normal → ¬ p ∣ Nat.card Z → Z ≤ Y := by
    intro Z hZ hZp
    refine le_sup_right.trans (hYm (y := Y ⊔ Z) ⟨inferInstance, fun h => ?_⟩ le_sup_left)
    have h1 : Y.relIndex (Y ⊔ Z) * Nat.card Y = Nat.card (Y ⊔ Z : Subgroup L) := by
      rw [← (Y.subgroupOf (Y ⊔ Z)).index_mul_card,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : Y ≤ Y ⊔ Z)).toEquiv]
      rfl
    rw [← h1, Subgroup.relIndex_sup_left] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact hZp (h.trans (Subgroup.relIndex_dvd_card _ _))
    · exact hYp h
  have hYG : (Y.map L.subtype).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨y, hy, rfl⟩ g
    let φ : L ≃* L := MulAut.conjNormal g
    have h1 := hup (Y.map φ.toMonoidHom) (hYn.map _ φ.surjective)
      (by rw [Subgroup.card_map_of_injective (f := φ.toMonoidHom) φ.injective]; exact hYp)
    exact ⟨φ y, h1 ⟨y, hy, rfl⟩, rfl⟩
  have h2 := hO _ hYG (by rwa [Subgroup.card_map_of_injective L.subtype_injective])
  rw [Subgroup.map_eq_bot_iff_of_injective _ L.subtype_injective] at h2
  exact le_bot_iff.mp (h2 ▸ hKY)
theorem elem_exp {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (X : Subgroup G) [hX : X.Normal]
    (hmin : ∀ Y : Subgroup G, Y.Normal → Y ≤ X → Y = ⊥ ∨ Y = X)
    (hcomm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) (hd : p ∣ Nat.card X) :
    ∀ x ∈ X, x ^ p = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  let Q : Subgroup G :=
    { carrier := {x | x ∈ X ∧ x ^ p = 1}
      one_mem' := ⟨X.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb => ⟨X.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨X.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hQn : Q.Normal := ⟨fun x hx g => ⟨hX.conj_mem x hx.1 g, by rw [conj_pow, hx.2]; simp⟩⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  rcases hmin Q hQn (fun x hx => hx.1) with h | h
  · exfalso
    have h1 : (z : G) ∈ Q := ⟨z.2, by
      rw [← hz, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]⟩
    rw [h, Subgroup.mem_bot] at h1
    rw [show z = 1 from Subtype.ext h1, orderOf_one] at hz
    exact hp.one_lt.ne hz
  · intro x hx
    rw [← h] at hx
    exact hx.2

/-- the central element, from an abelian minimal normal subgroup `L` -/
theorem central_of_abelian {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hO : ∀ D : Subgroup G, D.Normal → ¬ p ∣ Nat.card D → D = ⊥)
    (hsq : p ^ 2 ∣ Nat.card G) (hcl : ∀ h : G, ¬ p ^ 2 ∣ (centralizer {h}).index)
    (L : Subgroup G) (hLn : L.Normal) (hLb : L ≠ ⊥)
    (hLm : ∀ Y : Subgroup G, Y.Normal → Y ≤ L → Y = ⊥ ∨ Y = L)
    (hLc : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) :
    ∃ w : G, orderOf w = p ∧ w ∈ center G := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hidx : ∀ V : Subgroup G, V.Normal → IsPGroup p V → ∀ h : G,
      (centralizer {h}).relIndex V ∣ p := by
    intro V hV hVp h
    obtain ⟨k, hk⟩ := hVp.index ((centralizer {h}).subgroupOf V)
    change (centralizer {h}).relIndex V = p ^ k at hk
    have h1 := relIdx_dvd (centralizer {h}) V
    rw [hk] at h1 ⊢
    have : k ≤ 1 := by
      by_contra! hcon
      exact hcl h ((pow_dvd_pow p hcon).trans h1)
    exact (pow_dvd_pow p this).trans (by rw [pow_one])
  have hLd : p ∣ Nat.card L := by
    by_contra h
    exact hLb (hO L hLn h)
  have hLe := elem_exp hp L hLm hLc hLd
  have hLpg : IsPGroup p L := fun x => ⟨1, Subtype.ext (by simpa using hLe x x.2)⟩
  have hfin : L ≤ center G → ∃ w : G, orderOf w = p ∧ w ∈ center G := by
    intro h
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hLd
    exact ⟨z, (Subgroup.orderOf_coe z).trans hz, h z.2⟩
  rcases min_order hp L hLb hLm hLc (hidx L hLn hLpg) with h | hLp
  · exact hfin h
  by_cases hLcen : L ≤ center G
  · exact hfin hLcen
  obtain ⟨x0, hx0, hx0c⟩ := SetLike.not_le_iff_exists.mp hLcen
  rw [Subgroup.mem_center_iff] at hx0c
  push Not at hx0c
  obtain ⟨h0, hh0⟩ := hx0c
  -- an element that moves `L` has no fixed points on `L`
  have hfree : ∀ h : G, h * x0 ≠ x0 * h → ∀ l ∈ L, h * l = l * h → l = 1 := by
    intro h hh l hl hc
    by_contra h1
    apply hh
    have h2 : x0 ∈ zpowers l := by
      have h3 : zpowers l = L := by
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hl) ?_
        rw [Nat.card_zpowers, hLp]
        exact (orderOf_eq_prime (hLe l hl) h1).ge
      rw [h3]; exact hx0
    obtain ⟨k, rfl⟩ := h2
    exact ((show Commute h l from hc).zpow_right k).eq
  let M := centralizer (L : Set G)
  have hMn : M.Normal := Subgroup.normal_centralizer
  have hMmem : ∀ m, m ∈ M ↔ ∀ l ∈ L, l * m = m * l := fun m => Subgroup.mem_centralizer_iff
  have hLM : L ≤ M := fun x hx => (hMmem x).mpr fun l hl => hLc l hl x hx
  let φ : G →* MulAut L := MulAut.conjNormal
  have hφ : ∀ g, g ∈ φ.ker ↔ g ∈ M := by
    intro g
    rw [MonoidHom.mem_ker, hMmem]
    constructor
    · intro h l hl
      have h1 : g * l * g⁻¹ = l := by
        have := congrArg Subtype.val (DFunLike.congr_fun h (⟨l, hl⟩ : L))
        simpa [φ] using this
      nth_rewrite 1 [← h1]; group
    · intro h
      ext l
      have := h l l.2
      simp [φ, ← this]
  have hker : φ.ker = M := Subgroup.ext hφ
  have hLcyc : IsCyclic L := isCyclic_of_prime_card hLp
  have hcommM : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ M := by
    intro a b
    rw [← hφ, MonoidHom.mem_ker]
    let e := IsCyclic.mulAutMulEquiv L
    apply e.injective
    simp only [map_mul, map_inv, map_one]
    rw [mul_comm (e (φ a)) (e (φ b))]
    simp
  have hMi : ¬ p ∣ M.index := by
    intro h
    rw [← hker, Subgroup.index_ker] at h
    have h1 := h.trans (Subgroup.card_subgroup_dvd_card φ.range)
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv L).toEquiv, hLp, Nat.card_eq_fintype_card,
      ZMod.card_units] at h1
    have := Nat.le_of_dvd (by have := hp.two_le; omega) h1
    have := hp.two_le
    omega
  have hM2 : p ^ 2 ∣ Nat.card M := by
    rw [← M.index_mul_card] at hsq
    exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hMi)).dvd_of_dvd_mul_left hsq
  let π := QuotientGroup.mk' L
  have hNb : M.map π ≠ ⊥ := by
    intro h
    have h1 : M ≤ L := by
      intro m hm
      have h2 : π m ∈ M.map π := ⟨m, hm, rfl⟩
      rw [h, Subgroup.mem_bot] at h2
      exact (QuotientGroup.eq_one_iff m).mp h2
    have h2 := hM2.trans (Subgroup.card_dvd_of_le h1)
    rw [hLp] at h2
    have := Nat.le_of_dvd hp.pos h2
    nlinarith [hp.two_le]
  obtain ⟨X, hXn, hXb, hXN, hXm⟩ := exists_min (M.map π)
    (hMn.map π (QuotientGroup.mk'_surjective L)) hNb
  let V := X.comap π
  have hVn : V.Normal := hXn.comap π
  have hLV : L ≤ V := by
    intro l hl
    have : π l = 1 := (QuotientGroup.eq_one_iff l).mpr hl
    change π l ∈ X
    rw [this]; exact X.one_mem
  have hVM : V ≤ M := by
    intro v hv
    obtain ⟨m, hm, h⟩ := hXN hv
    have h1 : m⁻¹ * v ∈ L := QuotientGroup.eq.mp h
    have := M.mul_mem hm (hLM h1)
    simpa using this
  have hVL : ¬ V ≤ L := by
    intro h
    apply hXb
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective L x
    exact (QuotientGroup.eq_one_iff v).mpr (h hx)
  have hVc : ∀ l ∈ L, ∀ v ∈ V, l * v = v * l := fun l hl v hv => (hMmem v).mp (hVM hv) l hl
  have hXp : p ∣ Nat.card X := by
    by_contra hcon
    have h1 : L.relIndex V = Nat.card X := by
      have h2 : (π.subgroupComap X).ker = L.subgroupOf V := by
        ext v
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        constructor
        · intro h
          exact (QuotientGroup.eq_one_iff (v : G)).mp (congrArg Subtype.val h)
        · intro h
          exact Subtype.ext ((QuotientGroup.eq_one_iff (v : G)).mpr h)
      change (L.subgroupOf V).index = _
      rw [← h2, Subgroup.index_ker, MonoidHom.range_eq_top.mpr
        (π.subgroupComap_surjective_of_surjective X (QuotientGroup.mk'_surjective L)),
        Subgroup.card_top]
    obtain ⟨K, hKn, hKb, hKp⟩ := split_off hp L V hLp hLV hVc (h1 ▸ hcon) hVL
    exact hKb (hO K hKn hKp)
  have hXc : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := by
    by_contra hna
    obtain ⟨w, hw, hpw⟩ := coset_class hp X hXm hna hXp (π h0)
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective L w
    have hv : v ∈ V := hw
    apply hcl (h0 * v)
    refine two_step _ ((centralizer {π (h0 * v)}).comap π) L V ?_ ?_ ?_ ?_
    · intro g hg
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact congrArg π (Subgroup.mem_centralizer_singleton_iff.mp hg)
    · intro l hl
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      rw [show π l = 1 from (QuotientGroup.eq_one_iff l).mpr hl, one_mul, mul_one]
    · have h2 : centralizer {h0 * v} ⊓ L = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        rintro x ⟨hx, hxL⟩
        have h3 : x * (h0 * v) = h0 * v * x := Subgroup.mem_centralizer_singleton_iff.mp hx
        have h4 := hVc x hxL v hv
        apply hfree h0 hh0 x hxL
        apply mul_right_cancel (b := v)
        calc h0 * x * v = h0 * (x * v) := by group
          _ = h0 * v * x := by rw [h4]; group
          _ = x * h0 * v := by rw [← h3]; group
      rw [← Subgroup.inf_relIndex_right, h2, Subgroup.relIndex_bot_left, hLp]
    · rw [Subgroup.relIndex_comap,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective L), map_mul]
      exact hpw
  have hXe := elem_exp hp X hXm hXc hXp
  have hVp : IsPGroup p V := by
    intro v
    refine ⟨2, Subtype.ext ?_⟩
    have h1 : (v : G) ^ p ∈ L := (QuotientGroup.eq_one_iff _).mp (hXe _ v.2)
    change (v : G) ^ p ^ 2 = 1
    rw [pow_two, pow_mul]
    exact hLe _ h1
  -- decomposition for an element that moves `L`
  have hdec : ∀ h : G, h * x0 ≠ x0 * h → ∀ v ∈ V, ∃ l ∈ L, ∃ c ∈ V, h * c = c * h ∧ v = l * c := by
    intro h hh v hv
    let C := (centralizer {h}).subgroupOf V
    have hi := hidx V hVn hVp h
    let f : L → V ⧸ C := fun l => ((⟨l, hLV l.2⟩ : V) : V ⧸ C)
    have hf : Function.Injective f := by
      intro a b hab
      have h1 := QuotientGroup.eq.mp hab
      have h2 : ((a : G)⁻¹ * b) * h = h * ((a : G)⁻¹ * b) :=
        Subgroup.mem_centralizer_singleton_iff.mp h1
      have h3 := hfree h hh _ (L.mul_mem (L.inv_mem a.2) b.2) h2.symm
      exact Subtype.ext (inv_mul_eq_one.mp h3)
    have hcardle : Nat.card (V ⧸ C) ≤ Nat.card L := by
      rw [hLp]
      exact Nat.le_of_dvd hp.pos hi
    have hs : Function.Surjective f :=
      ((Nat.bijective_iff_injective_and_card f).mpr
        ⟨hf, le_antisymm (Nat.card_le_card_of_injective f hf) hcardle⟩).2
    obtain ⟨l, hl⟩ := hs ((⟨v, hv⟩ : V) : V ⧸ C)
    have h1 := QuotientGroup.eq.mp hl
    have h2 : ((l : G)⁻¹ * v) * h = h * ((l : G)⁻¹ * v) :=
      Subgroup.mem_centralizer_singleton_iff.mp h1
    exact ⟨l, l.2, (l : G)⁻¹ * v, V.mul_mem (V.inv_mem (hLV l.2)) hv, h2.symm, by group⟩
  have htriv1 : ∀ h : G, h * x0 ≠ x0 * h → ∀ v ∈ V, h * v * h⁻¹ * v⁻¹ ∈ L := by
    intro h hh v hv
    obtain ⟨l, hl, c, -, hc, rfl⟩ := hdec h hh v hv
    have : h * (l * c) * h⁻¹ * (l * c)⁻¹ = (h * l * h⁻¹) * l⁻¹ := by
      calc h * (l * c) * h⁻¹ * (l * c)⁻¹ = h * l * h⁻¹ * (h * c) * h⁻¹ * c⁻¹ * l⁻¹ := by group
        _ = _ := by rw [hc]; group
    rw [this]
    exact L.mul_mem (hLn.conj_mem l hl h) (L.inv_mem hl)
  have htriv : ∀ h : G, ∀ v ∈ V, h * v * h⁻¹ * v⁻¹ ∈ L := by
    intro h v hv
    by_cases hh : h * x0 = x0 * h
    · have hhh : (h * h0) * x0 ≠ x0 * (h * h0) := by
        intro hcon
        apply hh0
        have h1 : h * (h0 * x0 * h0⁻¹) = x0 * h := by
          calc h * (h0 * x0 * h0⁻¹) = (h * h0) * x0 * h0⁻¹ := by group
            _ = x0 * h := by rw [hcon]; group
        rw [← hh] at h1
        have h2 := mul_left_cancel h1
        exact mul_inv_eq_iff_eq_mul.mp h2
      have a1 := htriv1 h0 hh0 v hv
      have a2 := htriv1 _ hhh v hv
      have : h * v * h⁻¹ * v⁻¹ = (h * (h0 * v * h0⁻¹ * v⁻¹)⁻¹ * h⁻¹) *
          (h * h0 * v * (h * h0)⁻¹ * v⁻¹) := by group
      rw [this]
      exact L.mul_mem (hLn.conj_mem _ (L.inv_mem a1) h) a2
    · exact htriv1 h hh v hv
  let C := centralizer {h0}
  have hCmem : ∀ x, x ∈ C ↔ x * h0 = h0 * x := fun x => Subgroup.mem_centralizer_singleton_iff
  -- `M` centralizes `V`
  have hMV : ∀ m ∈ M, ∀ v ∈ V, m * v = v * m := by
    by_contra! hcon
    obtain ⟨m, hm, v, hv, hmv⟩ := hcon
    let M0 := M ⊓ centralizer (V : Set G)
    have hM0n : M0.Normal := inferInstance
    have hC0 : C ⊓ M ≤ M0 := by
      rintro c ⟨hc, hcM⟩
      refine ⟨hcM, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro u hu
      obtain ⟨l, hl, e, he, h0e, rfl⟩ := hdec h0 hh0 u hu
      have h1 : c * e * c⁻¹ * e⁻¹ = 1 := by
        apply hfree h0 hh0 _ (htriv c e he)
        have b1 : Commute h0 c := ((hCmem c).mp hc).symm
        have b2 : Commute h0 e := h0e
        exact (((b1.mul_right b2).mul_right b1.inv_right).mul_right b2.inv_right).eq
      have h2 : c * e = e * c := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1; exact h1
      have h3 := (hMmem c).mp hcM l hl
      calc l * e * c = l * (c * e) := by rw [h2, mul_assoc]
        _ = c * (l * e) := by rw [← mul_assoc, h3, mul_assoc]
    have hp1 : p ∣ M0.relIndex M := by
      let q := QuotientGroup.mk' (M0.subgroupOf M)
      have h1 : orderOf (q ⟨m, hm⟩) = p := by
        apply orderOf_eq_prime
        · rw [← map_pow]
          apply (QuotientGroup.eq_one_iff _).mpr
          rw [Subgroup.mem_subgroupOf]
          refine ⟨M.pow_mem hm p, Subgroup.mem_centralizer_iff.mpr ?_⟩
          intro u hu
          have hl := htriv m u hu
          set l := m * u * m⁻¹ * u⁻¹ with hldef
          have e1 : m * u * m⁻¹ = l * u := by rw [hldef]; group
          have hml : l * m = m * l := (hMmem m).mp hm l hl
          have e2 : ∀ k : ℕ, m ^ k * u = l ^ k * u * m ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              have hc1 : Commute m (l ^ k) := (show Commute m l from hml.symm).pow_right k
              calc m ^ (k + 1) * u = m * (m ^ k * u) := by rw [pow_succ']; group
                _ = m * l ^ k * u * m ^ k := by rw [ih]; group
                _ = l ^ k * (m * u * m⁻¹) * m * m ^ k := by rw [hc1.eq]; group
                _ = l ^ (k + 1) * u * m ^ (k + 1) := by rw [e1, pow_succ l, pow_succ' m]; group
          have := e2 p
          rw [hLe l hl, one_mul] at this
          exact this.symm
        · intro h
          have h2 := (QuotientGroup.eq_one_iff _).mp h
          rw [Subgroup.mem_subgroupOf] at h2
          exact hmv ((Subgroup.mem_centralizer_iff.mp h2.2) v hv).symm
      have h2 := orderOf_dvd_natCard (q ⟨m, hm⟩)
      rw [h1] at h2
      exact h2
    have hLM0 : L ≤ M0 := fun l hl => ⟨hLM hl, Subgroup.mem_centralizer_iff.mpr
      fun u hu => (hVc l hl u hu).symm⟩
    have hp2 : p ∣ C.relIndex M0 := by
      have h1 : C.relIndex L = p := by
        have h2 : C ⊓ L = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]
          rintro x ⟨hx, hxL⟩
          exact hfree h0 hh0 x hxL ((hCmem x).mp hx).symm
        rw [← Subgroup.inf_relIndex_right, h2, Subgroup.relIndex_bot_left, hLp]
      rw [← h1]
      exact relIdx_dvd' C L M0 hLM0
    have h3 : (C ⊓ M).relIndex M0 = C.relIndex M0 := by
      rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right C, inf_assoc,
        inf_eq_right.mpr (inf_le_left : M0 ≤ M)]
    have h4 := Subgroup.relIndex_mul_relIndex (C ⊓ M) M0 M hC0 inf_le_left
    rw [h3, Subgroup.inf_relIndex_right] at h4
    apply hcl h0
    refine dvd_trans ?_ (relIdx_dvd C M)
    rw [← h4, pow_two]
    exact mul_dvd_mul hp2 hp1
  obtain ⟨v, hv, hvL⟩ := SetLike.not_le_iff_exists.mp hVL
  obtain ⟨l, hl, c, hcV, h0c, rfl⟩ := hdec h0 hh0 v hv
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hvL (by simpa using hl)
  have hcc : ∀ h : G, h * c = c * h := by
    intro h
    have h1 : h * c * h⁻¹ * c⁻¹ = 1 := by
      apply hfree h0 hh0 _ (htriv h c hcV)
      let m := h0⁻¹ * h⁻¹ * h0⁻¹⁻¹ * h⁻¹⁻¹
      have hm : m ∈ M := hcommM h0⁻¹ h⁻¹
      have hmc := hMV m hm c hcV
      have e1 : h0 * h = h * h0 * m := by simp only [m]; group
      have e2 : h0 * (h * c * h⁻¹) = (h * c * h⁻¹) * h0 := by
        have e3 : h0 * (h * c * h⁻¹) * h0⁻¹ = h * c * h⁻¹ := by
          calc h0 * (h * c * h⁻¹) * h0⁻¹ = (h0 * h) * c * (h0 * h)⁻¹ := by group
            _ = h * h0 * (m * c) * m⁻¹ * h0⁻¹ * h⁻¹ := by rw [e1]; group
            _ = h * (h0 * c) * h0⁻¹ * h⁻¹ := by rw [hmc]; group
            _ = h * c * h⁻¹ := by rw [h0c]; group
        exact mul_inv_eq_iff_eq_mul.mp e3
      exact ((show Commute h0 (h * c * h⁻¹) from e2).mul_right
        (show Commute h0 c from h0c).inv_right).eq
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1; exact h1
  have hcp : p ∣ orderOf c := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hVp) ⟨c, hcV⟩
    have hk' : orderOf c = p ^ k := by rw [← hk]; exact Subgroup.orderOf_coe (⟨c, hcV⟩ : V)
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero, orderOf_eq_one_iff] at hk'
      exact absurd hk' hc1
    · rw [hk']; exact dvd_pow_self p h.ne'
  refine ⟨c ^ (orderOf c / p), orderOf_pow_orderOf_div (orderOf_pos c).ne' hcp,
    Subgroup.pow_mem _ (Subgroup.mem_center_iff.mpr hcc) _⟩


/-- Without normal `p'`-subgroups there is a central element of order `p`, or the group is
almost simple. -/
theorem central_or_simple {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hO : ∀ D : Subgroup G, D.Normal → ¬ p ∣ Nat.card D → D = ⊥)
    (hsq : p ^ 2 ∣ Nat.card G) (hcl : ∀ h : G, ¬ p ^ 2 ∣ (centralizer {h}).index) :
    (∃ w : G, orderOf w = p ∧ w ∈ center G) ∨
      ∃ T : Subgroup G, T.Normal ∧ IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧
        centralizer (T : Set G) = ⊥ ∧ p ∣ Nat.card T := by
  by_cases hab : ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊥ ∧
      (∀ Y : Subgroup G, Y.Normal → Y ≤ L → Y = ⊥ ∨ Y = L) ∧ ∀ x ∈ L, ∀ y ∈ L, x * y = y * x
  · obtain ⟨L, h1, h2, h3, h4⟩ := hab
    exact Or.inl (central_of_abelian hp hO hsq hcl L h1 h2 h3 h4)
  right
  have hG : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have h1 := congrArg (fun K : Subgroup G => Nat.card K) h
    simp only [Subgroup.card_top, Subgroup.card_bot] at h1
    rw [h1] at hsq
    have := Nat.le_of_dvd one_pos hsq
    nlinarith [hp.two_le]
  obtain ⟨L, hLn, hLb, -, hLm⟩ := exists_min (⊤ : Subgroup G) inferInstance hG
  have hpd : ∀ X : Subgroup G, X.Normal → X ≠ ⊥ → p ∣ Nat.card X := fun X hX hXb => by
    by_contra h
    exact hXb (hO X hX h)
  have hLna : ¬ ∀ x ∈ L, ∀ y ∈ L, x * y = y * x := fun h => hab ⟨L, hLn, hLb, hLm, h⟩
  refine ⟨L, hLn, ?_, ?_, ?_, hpd L hLn hLb⟩
  · have hLt : (⊤ : Subgroup L) ≠ ⊥ := by
      intro h
      apply hLb
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have : (⟨x, hx⟩ : L) ∈ (⊥ : Subgroup L) := h ▸ Subgroup.mem_top _
      exact congrArg Subtype.val (Subgroup.mem_bot.mp this)
    obtain ⟨N, hNn, hNb, -, hNm⟩ := exists_min (⊤ : Subgroup L) inferInstance hLt
    by_cases hNt : N = ⊤
    · subst hNt
      have _ : Nontrivial L := (Subgroup.nontrivial_iff (G := L)).mp ⟨⊤, ⊥, hLt⟩
      exact ⟨fun Y hY => hNm Y hY le_top⟩
    exfalso
    let φ : G → (L ≃* L) := fun g => MulAut.conjNormal g
    have hφ : ∀ g (x : L), ((φ g x : L) : G) = g * x * g⁻¹ := fun g x => MulAut.conjNormal_apply g x
    have hNm' : ∀ g, (N.map (φ g).toMonoidHom).Normal := fun g => hNn.map _ (φ g).surjective
    have hdis : ∀ g, N.map (φ g).toMonoidHom ≠ N → N ⊓ N.map (φ g).toMonoidHom = ⊥ := by
      intro g hg
      have _ := hNm' g
      rcases hNm (N ⊓ N.map (φ g).toMonoidHom) inferInstance inf_le_left with h | h
      · exact h
      · exfalso
        apply hg
        refine (Subgroup.eq_of_le_of_card_ge (inf_eq_left.mp h) ?_).symm
        rw [Subgroup.card_map_of_injective (f := (φ g).toMonoidHom) (φ g).injective]
    have hNGb : N.map L.subtype ≠ ⊥ := fun h =>
      hNb ((Subgroup.map_eq_bot_iff_of_injective N L.subtype_injective).mp h)
    have hNa : ¬ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
      intro hNc
      have h1 : normalClosure (N.map L.subtype : Set G) = L := by
        rcases hLm _ inferInstance (normalClosure_le_normal (Subgroup.map_subtype_le N)) with h | h
        · exact absurd (le_bot_iff.mp (h ▸ subset_normalClosure)) hNGb
        · exact h
      have h2 : L ≤ centralizer (N.map L.subtype : Set G) := by
        nth_rewrite 1 [← h1]
        rw [normalClosure, closure_le]
        intro c hc
        obtain ⟨a, ⟨a', ha', rfl⟩, hac⟩ := Group.mem_conjugatesOfSet_iff.mp hc
        obtain ⟨g, rfl⟩ := isConj_iff.mp hac
        apply Subgroup.mem_centralizer_iff.mpr
        rintro _ ⟨b, hb, rfl⟩
        have hmem : φ g a' ∈ N.map (φ g).toMonoidHom := ⟨a', ha', rfl⟩
        have h3 : b * φ g a' = φ g a' * b := by
          by_cases hg : N.map (φ g).toMonoidHom = N
          · rw [hg] at hmem
            exact hNc b hb _ hmem
          · have _ := hNm' g
            exact (Subgroup.commute_of_normal_of_disjoint N (N.map (φ g).toMonoidHom) hNn (hNm' g)
              (disjoint_iff.mpr (hdis g hg)) b _ hb hmem).eq
        exact congrArg Subtype.val h3
      have h4 : N ≤ center L := by
        intro n hn
        rw [Subgroup.mem_center_iff]
        intro l
        exact Subtype.ext (Subgroup.mem_centralizer_iff.mp (h2 l.2) n ⟨n, hn, rfl⟩).symm
      apply hLna
      have h5 : (center L).map L.subtype = L := by
        rcases hLm _ inferInstance (Subgroup.map_subtype_le (center L)) with h | h
        · exact absurd (le_bot_iff.mp (h ▸ Subgroup.map_mono h4)) hNGb
        · exact h
      intro x hx y hy
      rw [← h5] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hx' ⟨y, hy⟩).symm
    have hNp : p ∣ Nat.card N := by
      by_contra h
      exact hNb (no_pprime hp hO L N hNn h)
    obtain ⟨g, hg⟩ : ∃ g, N.map (φ g).toMonoidHom ≠ N := by
      by_contra! hcon
      have h1 : (N.map L.subtype).Normal := by
        refine ⟨?_⟩
        rintro _ ⟨y, hy, rfl⟩ g
        have h2 : φ g y ∈ N := by
          rw [← hcon g]; exact ⟨y, hy, rfl⟩
        exact ⟨φ g y, h2, rfl⟩
      rcases hLm _ h1 (Subgroup.map_subtype_le N) with h | h
      · exact hNGb h
      · apply hNt
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy, hxy⟩ := h.ge x.2
        rwa [← Subtype.ext hxy]
    obtain ⟨a, ha, hpa⟩ := coset_class hp N hNm hNa hNp 1
    rw [one_mul] at hpa
    have _ := hNm' g
    have hpa' : p ∣ (centralizer {φ g a}).relIndex (N.map (φ g).toMonoidHom) := by
      rw [← Subgroup.relIndex_comap]
      have : (centralizer {φ g a}).comap (φ g).toMonoidHom = centralizer {a} := by
        ext x
        rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
          Subgroup.mem_centralizer_singleton_iff]
        change φ g x * φ g a = φ g a * φ g x ↔ _
        rw [← map_mul, ← map_mul, (φ g).injective.eq_iff]
      rw [this]; exact hpa
    have h1 := prod_class N (N.map (φ g).toMonoidHom) (hdis g hg) a (φ g a) ha ⟨a, ha, rfl⟩ hpa hpa'
    apply hcl ((a * φ g a : L) : G)
    refine (h1.trans ?_).trans (relIdx_dvd _ L)
    apply dvd_of_eq
    change _ = ((centralizer {((a * φ g a : L) : G)}).subgroupOf L).index
    congr 1
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext_iff
  · intro h
    exact hLna fun x hx y hy => congrArg Subtype.val (h.is_comm.comm (⟨x, hx⟩ : L) ⟨y, hy⟩)
  · by_contra hC
    obtain ⟨X, hXn, hXb, hXC, hXm⟩ := exists_min (centralizer (L : Set G)) inferInstance hC
    have hXna : ¬ ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := fun h => hab ⟨X, hXn, hXb, hXm, h⟩
    have hLX : L ⊓ X = ⊥ := by
      rcases hLm (L ⊓ X) inferInstance inf_le_left with h | h
      · exact h
      · exfalso
        apply hLna
        intro x hx y hy
        exact Subgroup.mem_centralizer_iff.mp (hXC ((inf_eq_left.mp h) hy)) x hx
    obtain ⟨a, ha, hpa⟩ := coset_class hp L hLm hLna (hpd L hLn hLb) 1
    obtain ⟨c, hc, hpc⟩ := coset_class hp X hXm hXna (hpd X hXn hXb) 1
    rw [one_mul] at hpa hpc
    exact hcl _ (prod_class L X hLX a c ha hc hpa hpc)

theorem core (SS : ∀ k N : ℕ, 0 < k → 2 * k ≤ N → ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k)
    {n p : ℕ} (hn : 8 ≤ n) (hp : p.Prime) (hpn : p ≤ n) (hnp : n < 2 * p)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) {G : Type} [Group G] [Finite G]
    (hc : center G = ⊥) (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hsq : ∀ x : G, ¬ p ^ 2 ∣ (conjugatesOf x).ncard) 
    (hAS : ∀ (A : Type) [Group A] [Finite A] (T : Subgroup A), T.Normal → IsSimpleGroup T →
      ¬ IsMulCommutative T → centralizer (T : Set A) = ⊥ → p ∣ Nat.card T → p ^ 2 ∣ Nat.card A →
      ∃ x : A, p ^ 2 ∣ (conjugatesOf x).ncard)
    (hG : p ^ 2 ∣ Nat.card G) : False := by
  have _ : Fact p.Prime := ⟨hp⟩
  let F : Set (Subgroup G) := {D | D.Normal ∧ ¬ p ∣ Nat.card D}
  obtain ⟨D, ⟨hDn, hDp⟩, hDm⟩ := (Set.toFinite F).exists_maximal ⟨⊥, inferInstance, by
    rw [Subgroup.card_bot]; exact hp.one_lt.ne' ∘ Nat.dvd_one.mp⟩
  let π := QuotientGroup.mk' D
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hsq' : p ^ 2 ∣ Nat.card (G ⧸ D) := by
      have h1 : Nat.card (G ⧸ D) * Nat.card D = Nat.card G := D.index_mul_card
      rw [← h1] at hG
      exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hDp)).dvd_of_dvd_mul_right hG
  have hcl' : ∀ h : G ⧸ D, ¬ p ^ 2 ∣ (centralizer {h}).index := by
      intro h hd
      obtain ⟨g, rfl⟩ := hπ h
      apply hsq g
      rw [class_eq_index]
      exact hd.trans (quot_index_dvd D g)
  obtain ⟨y, hy, hyc⟩ : ∃ y : G ⧸ D, orderOf y = p ∧ y ∈ center (G ⧸ D) := by
    refine (central_or_simple hp (by
      intro E hE hEp
      have h1 : Nat.card (E.comap π) = Nat.card E * Nat.card D := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero E.index_ne_zero_of_finite)
        rw [← mul_assoc, E.index_mul_card, ← Subgroup.index_comap_of_surjective E hπ,
          Subgroup.index_mul_card]
        exact (D.index_mul_card).symm
      have hle : D ≤ E.comap π := by
        intro d hd
        have : π d = 1 := (QuotientGroup.eq_one_iff d).mpr hd
        rw [Subgroup.mem_comap, this]; exact E.one_mem
      have h2 := hDm ⟨hE.comap π, fun h => by
        rw [h1] at h
        exact (hp.dvd_mul.mp h).elim hEp hDp⟩ hle
      rw [Subgroup.eq_bot_iff_forall]
      intro e he
      obtain ⟨g, rfl⟩ := hπ e
      exact (QuotientGroup.eq_one_iff g).mpr (h2 he)) hsq' hcl').resolve_right ?_
    rintro ⟨T, h1, h2, h3, h4, h5⟩
    obtain ⟨x, hx⟩ := hAS _ T h1 h2 h3 h4 h5 hsq'
    rw [class_eq_index] at hx
    exact hcl' x hx
  obtain ⟨w, hw, rfl⟩ := lift_order D hDp y hy
  have hwc : ∀ g : G, g * w * g⁻¹ * w⁻¹ ∈ D := by
    intro g
    apply (QuotientGroup.eq_one_iff _).mp
    have h1 : (g : G ⧸ D) * w = w * g := Subgroup.mem_center_iff.mp hyc g
    change (g : G ⧸ D) * w * (g : G ⧸ D)⁻¹ * (w : G ⧸ D)⁻¹ = 1
    rw [h1]; group
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [QuotientGroup.mk_one, orderOf_one] at hy
    exact hp.one_lt.ne hy
  have hmem : (conjugatesOf w).ncard ∈ classSizes G := ⟨w, rfl⟩
  rw [hN] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hx1 : (x : Equiv.Perm (Fin n)) ≠ 1 := by
    intro h
    have h0 : x = 1 := Subtype.ext h
    apply hw1
    have h1 : (centralizer {w}).index = 1 := by
      rw [← class_eq_index, ← hx, h0, class_eq_index, Subgroup.index_eq_one, eq_top_iff]
      intro z _
      rw [Subgroup.mem_centralizer_singleton_iff]; simp
    have h2 : w ∈ center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp
        ((Subgroup.index_eq_one.mp h1) ▸ Subgroup.mem_top g)
    rwa [hc, Subgroup.mem_bot] at h2
  exact no_class SS hn hp hpn hnp hmax (x : Equiv.Perm (Fin n)) hx1 (conjugatesOf w).ncard
    (fun t ht ht2 => hx ▸ alt_factor hn x t ht ht2)
    (fun t ht => class_parts D hDp w hw hwc ht)


theorem relidx_parts {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (D : Subgroup G)
    [D.Normal] (hD : ¬ p ∣ Nat.card D) (w : G) (hw : w ^ p = 1) {t : ℕ} (ht : t.Prime) :
    t ^ ((centralizer {w}).relIndex D).factorization t ≡ 1 [MOD p] := by
  have _ : Fact t.Prime := ⟨ht⟩
  let C := centralizer {w}
  let A := zpowers w
  have hA : IsPGroup p A := by
    rintro ⟨_, k, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (w ^ k) ^ p ^ 1 = 1
    rw [pow_one, ← zpow_natCast, zpow_comm, zpow_natCast, hw, one_zpow]
  let _ : MulDistribMulAction A D :=
    MulDistribMulAction.compHom D ((MulAut.conjNormal (H := D)).comp A.subtype)
  have hsm : ∀ (a : A) (x : D), ((a • x : D) : G) = (a : G) * x * (a : G)⁻¹ := fun a x => rfl
  have hmod := coprime_mod (t := t) hA hD
  have hfix : Nat.card (FixedPoints.subgroup A D) = Nat.card (C.subgroupOf D) := by
    congr 2
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      have h1 := congrArg Subtype.val (h ⟨w, mem_zpowers w⟩)
      rw [hsm] at h1
      have h1 : w * (x : G) * w⁻¹ = x := h1
      nth_rewrite 1 [← h1]
      group
    · rintro h ⟨_, k, rfl⟩
      apply Subtype.ext
      rw [hsm]
      have h1 : Commute (w ^ k) (x : G) := (show Commute (x : G) w from h).symm.zpow_left k
      change w ^ k * (x : G) * (w ^ k)⁻¹ = x
      rw [h1.eq]; group
  rw [hfix] at hmod
  have hidx : (centralizer {w}).relIndex D * Nat.card (C.subgroupOf D) = Nat.card D :=
    (C.subgroupOf D).index_mul_card
  have hN0 : (centralizer {w}).relIndex D ≠ 0 := by
    intro h
    rw [h, zero_mul] at hidx
    exact Nat.card_pos.ne hidx
  rw [← hidx, Nat.factorization_mul hN0 Nat.card_pos.ne', Finsupp.add_apply, pow_add] at hmod
  have hpp : p.Prime := Fact.out
  by_cases htp : t = p
  · subst htp
    have : ((centralizer {w}).relIndex D).factorization t = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hD (hidx ▸ h.mul_right _)
    rw [this, pow_zero]
  · refine Nat.ModEq.cancel_right_of_coprime (c := t ^ (Nat.card (C.subgroupOf D)).factorization t)
      ?_ (by rwa [one_mul])
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp ht).mpr (Ne.symm htp))


theorem relIdx_sup {G : Type} [Group G] [Finite G] (C V : Subgroup G) [V.Normal] :
    C.relIndex V = C.relIndex (C ⊔ V) := by
  have h1 : V.relIndex (C ⊔ V) = V.relIndex C := by rw [sup_comm]; exact Subgroup.relIndex_sup_left _ _ 
  have a1 : Nat.card (V.subgroupOf C) = Nat.card (C.subgroupOf V) := by
    rw [← Subgroup.card_map_of_injective C.subtype_injective,
      ← Subgroup.card_map_of_injective V.subtype_injective, Subgroup.subgroupOf_map_subtype,
      Subgroup.subgroupOf_map_subtype, inf_comm]
  have a2 : V.relIndex C * Nat.card (V.subgroupOf C) = Nat.card C := (V.subgroupOf C).index_mul_card
  have a3 : C.relIndex V * Nat.card (C.subgroupOf V) = Nat.card V := (C.subgroupOf V).index_mul_card
  have a4 : V.relIndex (C ⊔ V) * Nat.card V = Nat.card (C ⊔ V : Subgroup G) := by
    rw [← (V.subgroupOf (C ⊔ V)).index_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : V ≤ C ⊔ V)).toEquiv]
    rfl
  have a5 : C.relIndex (C ⊔ V) * Nat.card C = Nat.card (C ⊔ V : Subgroup G) := by
    rw [← (C.subgroupOf (C ⊔ V)).index_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : C ≤ C ⊔ V)).toEquiv]
    rfl
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
  rw [a5, ← a4, h1, ← a2, ← a3, a1]; ring

theorem index_of_cover {G : Type} [Group G] [Finite G] (C D : Subgroup G)
    (hsup : ∀ g : G, ∃ x ∈ D, x⁻¹ * g ∈ C) : C.index = (C.subgroupOf D).index := by
  symm
  let φ : D ⧸ C.subgroupOf D → G ⧸ C := Quotient.map' (fun x : D => (x : G)) (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h)
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro a b
    refine Quotient.inductionOn₂' a b fun a b h => ?_
    apply QuotientGroup.eq.mpr
    exact (QuotientGroup.eq (s := C) (a := (a : G)) (b := (b : G))).mp h
  · intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨x, hx, h⟩ := hsup g
    exact ⟨((⟨x, hx⟩ : D) : D ⧸ C.subgroupOf D), QuotientGroup.eq.mpr h⟩

theorem cent_sub {G : Type} [Group G] (H : Subgroup G) (x : H) :
    (centralizer {(x : G)}).subgroupOf H = centralizer {x} := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

theorem subnormal_rel {G : Type} [Group G] [Finite G] (C H : Subgroup G) (hH : H.IsSubnormal) :
    C.relIndex H ∣ C.index := by
  induction hH with
  | top => rw [Subgroup.relIndex_top_right]
  | step H K hle _ hN ih =>
    refine dvd_trans ?_ ih
    have := relIdx_dvd (C.subgroupOf K) (H.subgroupOf K)
    rwa [Subgroup.relIndex_subgroupOf hle] at this

/-- A subnormal subgroup of order divisible by `p` contains all elements of order `p` when
`p` divides the group order once. -/
theorem subnormal_mem {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (hG : ¬ p ^ 2 ∣ Nat.card G) (H : Subgroup G) (hH : H.IsSubnormal) (hd : p ∣ Nat.card H)
    (x : G) (hx : orderOf x = p) : x ∈ H := by
  induction hH with
  | top => exact Subgroup.mem_top x
  | step H K hle _ hN ih =>
    have hxK : x ∈ K := ih (hd.trans (Subgroup.card_dvd_of_le hle))
    let q := QuotientGroup.mk' (H.subgroupOf K)
    have h1 : orderOf (q ⟨x, hxK⟩) ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← map_pow]
      have : (⟨x, hxK⟩ : K) ^ p = 1 := Subtype.ext (by
        change x ^ p = 1
        rw [← hx, pow_orderOf_eq_one])
      rw [this, map_one]
    rcases (Nat.dvd_prime hp).mp h1 with h | h
    · have h2 : q ⟨x, hxK⟩ = 1 := orderOf_eq_one_iff.mp h
      have h3 : (⟨x, hxK⟩ : K) ∈ H.subgroupOf K := (QuotientGroup.eq_one_iff _).mp h2
      exact h3
    · exfalso
      apply hG
      have h2 : p ∣ H.relIndex K := h ▸ orderOf_dvd_natCard (q ⟨x, hxK⟩)
      have h3 : H.relIndex K * Nat.card H = Nat.card K := by
        rw [← (H.subgroupOf K).index_mul_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
        rfl
      refine dvd_trans ?_ (Subgroup.card_subgroup_dvd_card K)
      rw [← h3, pow_two]
      exact mul_dvd_mul h2 hd

theorem normalizer_rel {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G] (x : G)
    (hx : orderOf x = p) :
    centralizer {x} ≤ normalizer (zpowers x : Set G) ∧
      (centralizer {x}).relIndex (normalizer (zpowers x : Set G)) ∣ p - 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hc : centralizer (zpowers x : Set G) = centralizer {x} := by
    ext y
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (mem_zpowers x)).symm
    · rintro h _ ⟨k, rfl⟩
      exact ((show Commute y x from h).zpow_right k).symm.eq
  rw [← hc]
  refine ⟨Subgroup.centralizer_le_normalizer _, ?_⟩
  have hcard : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have h1 := Subgroup.normalizerMonoidHom_ker (zpowers x)
  change ((centralizer (zpowers x : Set G)).subgroupOf _).index ∣ _
  rw [← h1, Subgroup.index_ker]
  refine (Subgroup.card_subgroup_dvd_card _).trans ?_
  have _ : IsCyclic (zpowers x) := isCyclic_of_prime_card hcard
  rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (zpowers x)).toEquiv, hcard,
    Nat.card_eq_fintype_card, ZMod.card_units]

/-- If a prime `r < p` divides the class size of an element of order `p`, then it divides the
order of the simple section of order divisible by `p`. -/
theorem section_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r < p) (hr1 : ¬ r ∣ p - 1)
    {G : Type} [Group G] [Finite G] (hG : ¬ p ^ 2 ∣ Nat.card G) (H : Subgroup G)
    (hH : H.IsSubnormal) (S : Type) [Group S] [Finite S] (f : H →* S)
    (hf : Function.Surjective f) (hS : p ∣ Nat.card S) (x : G) (hx : orderOf x = p)
    (hr2 : ¬ r ^ 2 ∣ (centralizer {x}).index) (hrx : r ∣ (centralizer {x}).index) :
    r ∣ Nat.card S := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hHd : p ∣ Nat.card H := hS.trans (Subgroup.card_dvd_of_surjective f hf)
  have hall := subnormal_mem hp hG H hH hHd
  have hfac : (Nat.card H).factorization p = 1 := by
    apply le_antisymm
    · by_contra! h
      exact hG (((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h).trans
        (Subgroup.card_subgroup_dvd_card H))
    · exact hp.factorization_pos_of_dvd Nat.card_pos.ne' hHd
  have hsyl : ∀ y : H, orderOf y = p → ∃ P : Sylow p H, (P : Subgroup H) = zpowers y := by
    intro y hy
    exact ⟨Sylow.ofCard (zpowers y) (by rw [Nat.card_zpowers, hy, hfac, pow_one]), rfl⟩
  let x' : H := ⟨x, hall x hx⟩
  have hx' : orderOf x' = p := (Subgroup.orderOf_coe x').symm.trans hx
  let N := normalizer (zpowers x : Set G)
  let N1 := normalizer (zpowers x' : Set H)
  obtain ⟨hCN, hCNd⟩ := normalizer_rel hp x hx
  have hN : r ∣ N.index := by
    rw [← Subgroup.relIndex_mul_index hCN] at hrx
    exact (hr.dvd_mul.mp hrx).resolve_left fun h => hr1 (h.trans hCNd)
  have hcov : ∀ g : G, ∃ h ∈ H, h⁻¹ * g ∈ N := by
    intro g
    have hy : orderOf (g * x * g⁻¹) = p := by
      rw [← hx]
      exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    let y : H := ⟨g * x * g⁻¹, hall _ hy⟩
    obtain ⟨P, hP⟩ := hsyl x' hx'
    obtain ⟨Q, hQ⟩ := hsyl y ((Subgroup.orderOf_coe y).symm.trans hy)
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P Q
    refine ⟨h, h.2, ?_⟩
    have h1 : ∀ z ∈ zpowers x, ((h : G)⁻¹ * g : G) * z * ((h : G)⁻¹ * g : G)⁻¹ ∈ zpowers x := by
      rintro _ ⟨k, rfl⟩
      have h2 : y ^ k ∈ (Q : Subgroup H) := hQ ▸ ⟨k, rfl⟩
      rw [← hh] at h2
      obtain ⟨z, hz, hzy⟩ := h2
      have hz' : z ∈ zpowers x' := hP ▸ hz
      obtain ⟨m, rfl⟩ := hz'
      refine ⟨m, ?_⟩
      have h3 : (h : G) * x ^ m * (h : G)⁻¹ = (g * x * g⁻¹) ^ k := congrArg Subtype.val hzy
      rw [conj_zpow] at h3
      change x ^ m = ((h : G)⁻¹ * g : G) * x ^ k * ((h : G)⁻¹ * g : G)⁻¹
      calc x ^ m = (h : G)⁻¹ * ((h : G) * x ^ m * (h : G)⁻¹) * h := by group
        _ = _ := by rw [h3]; group
    exact Subgroup.mem_normalizer_fintype (S := (zpowers x : Set G)) h1
  have hN' : N.subgroupOf H ≤ N1 := by
    intro h hh
    refine Subgroup.mem_normalizer_fintype (S := (zpowers x' : Set H)) ?_
    rintro _ ⟨k, rfl⟩
    have h1 := (Subgroup.mem_normalizer_iff.mp (Subgroup.mem_subgroupOf.mp hh) (x ^ k)).mp ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, Subtype.ext hm⟩
  have hN1' : N1 ≤ N.subgroupOf H := by
    intro h hh
    refine Subgroup.mem_normalizer_fintype (S := (zpowers x : Set G)) ?_
    rintro _ ⟨k, rfl⟩
    have h1 := (Subgroup.mem_normalizer_iff.mp hh (x' ^ k)).mp ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, congrArg Subtype.val hm⟩
  have hN1 : r ∣ N1.index := by
    rw [← le_antisymm hN' hN1', ← index_of_cover N H hcov]; exact hN
  by_contra hrS
  let L := f.ker
  have hLi : L.index = Nat.card S := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
  have hLp : ¬ p ∣ Nat.card L := by
    intro h
    apply hG
    refine dvd_trans ?_ (Subgroup.card_subgroup_dvd_card H)
    rw [← L.index_mul_card, hLi, pow_two]
    exact mul_dvd_mul hS h
  have h1 : r ∣ N1.relIndex L := by
    rw [relIdx_sup]
    rw [← Subgroup.relIndex_mul_index (le_sup_left : N1 ≤ N1 ⊔ L)] at hN1
    refine (hr.dvd_mul.mp hN1).resolve_right fun h => hrS ?_
    rw [← hLi]
    exact h.trans (Subgroup.index_dvd_of_le le_sup_right)
  obtain ⟨hC1, -⟩ := normalizer_rel hp x' hx'
  have h2 : r ∣ (centralizer {x'}).relIndex L := h1.trans (Subgroup.relIndex_dvd_of_le_left L hC1)
  have h3 : ¬ r ^ 2 ∣ (centralizer {x'}).relIndex L := by
    intro h
    apply hr2
    refine (h.trans (relIdx_dvd _ L)).trans ?_
    rw [← cent_sub]
    exact subnormal_rel _ H hH
  have h0 : (centralizer {x'}).relIndex L ≠ 0 := fun h => h3 (h ▸ dvd_zero _)
  have h4 : ((centralizer {x'}).relIndex L).factorization r = 1 := by
    apply le_antisymm
    · by_contra! h
      exact h3 ((hr.pow_dvd_iff_le_factorization h0).mpr h)
    · exact hr.factorization_pos_of_dvd h0 h2
  have h5 := relidx_parts L hLp x' (by rw [← hx', pow_orderOf_eq_one]) hr
  rw [h4, pow_one] at h5
  have h6 : r % p = 1 % p := h5
  rw [Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hp.one_lt] at h6
  exact hr.one_lt.ne' h6

/-- class sizes of a section of a subnormal subgroup divide class sizes of the group -/
theorem section_class_dvd {G : Type} [Group G] [Finite G] (H : Subgroup G) (hH : H.IsSubnormal)
    (S : Type) [Group S] [Finite S] (f : H →* S) (hf : Function.Surjective f) (h : H) :
    (conjugatesOf (f h)).ncard ∣ (conjugatesOf (h : G)).ncard := by
  rw [class_eq_index, class_eq_index]
  refine dvd_trans ?_ (subnormal_rel _ H hH)
  change _ ∣ ((centralizer {(h : G)}).subgroupOf H).index
  rw [cent_sub, ← (centralizer {f h}).index_comap_of_surjective hf]
  apply Subgroup.index_dvd_of_le
  intro a ha
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp ha]


theorem sq_not_dvd_factorial {n r : ℕ} (hr : r.Prime)
    (hlo : r ≤ n) (hhi : n < 2 * r) : ¬ r ^ 2 ∣ n.factorial := by
  let _ : Fact r.Prime := ⟨hr⟩
  have he : r * 1 + (n - r) = n := by omega
  have hv := padicValNat_factorial_mul_add (p := r) (n := n - r) 1 (by omega)
  rw [he, padicValNat_factorial_mul] at hv
  simp only [Nat.factorial_one, padicValNat_one_right, zero_add] at hv
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), hv]
  decide

/-- **Almost simple groups.** Let `A` have a nonabelian simple normal subgroup `T` with trivial
centralizer, and let `p ≥ 5` be a prime divisor of `|T|` with `p ^ 2 ∣ |A|`. Then some class
size of `A` is divisible by `p ^ 2`. (By the classification `p ^ 2 ∣ |T|`, and `T` has a
`p`-block of defect zero by Granville and Ono.) -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ (A : Type) [Group A] [Finite A] (T : Subgroup A), T.Normal →
    IsSimpleGroup T → ¬ IsMulCommutative T → centralizer (T : Set A) = ⊥ → p ∣ Nat.card T →
      p ^ 2 ∣ Nat.card A → ∃ x : A, p ^ 2 ∣ (conjugatesOf x).ncard

/-- **Recognition among simple groups.** For `n = 8` and for `n ≥ 13`, a finite nonabelian simple
group whose order has no prime divisor above `n` and is divisible by all primes in `(n / 2, n]`,
and whose class sizes divide class sizes of the alternating group of degree `n`, is
alternating. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 8 ∨ 13 ≤ n) → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → (∀ r : ℕ, r.Prime → r ∣ Nat.card S → r ≤ n) →
      (∀ r : ℕ, r.Prime → r ≤ n → n < 2 * r → r ∣ Nat.card S) →
      (∀ s : S, ∃ t : alternatingGroup (Fin n), (conjugatesOf s).ncard ∣ (conjugatesOf t).ncard) →
        ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

/-- **Large primes.** The order of `G` has `p`-part `p`. If a prime `r` with `n / 2 < r < p`
divides no class size of an element of order `p`, then it still divides the order of the
composition factor of order divisible by `p`. -/
def H3 : Prop :=
  ∀ n p r : ℕ, 8 ≤ n → p.Prime → p ≤ n → (∀ q : ℕ, q.Prime → q ≤ n → q ≤ p) →
    r.Prime → r < p → n < 2 * r →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ q : ℕ, q.Prime → (q ∣ Nat.card G ↔ q ≤ n)) → ¬ p ^ 2 ∣ Nat.card G →
      (∀ x : G, orderOf x = p → ¬ r ∣ (conjugatesOf x).ncard) →
      ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → ¬ IsMulCommutative S →
        r ∣ Nat.card S

/-- **Small degrees.** The statement for `9 ≤ n ≤ 12`, where the order of `G` has `p`-part `p` and
the composition factor has order divisible by all primes in `(n / 2, n]`. -/
def H4 : Prop :=
  ∀ n p : ℕ, 9 ≤ n → n ≤ 12 → p.Prime → p ≤ n → (∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) →
    ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r ≤ n)) → ¬ p ^ 2 ∣ Nat.card G →
      ∀ H : Subgroup G, H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
        (f : H →* S), Function.Surjective f → p ∣ Nat.card S → ¬ IsMulCommutative S →
        (∀ r : ℕ, r.Prime → r ≤ n → n < 2 * r → r ∣ Nat.card S) →
        (∀ s : S, ∃ t : alternatingGroup (Fin n),
          (conjugatesOf s).ncard ∣ (conjugatesOf t).ncard) →
        ∃ m : ℕ, Nonempty (S ≃* alternatingGroup (Fin m))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_209953_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n p hn hp hpn hnp hmax G _ _ hc hN hprimes hsq H hH S _ _ _ f hf hd hnc
  have hG : ¬ p ^ 2 ∣ Nat.card G := fun hG =>
    core SylvesterSchurOMA.sylvester hn hp hpn hnp hmax hc hN hsq (h1 p hp (by omega)) hG
  have hcls : ∀ g : G, ∃ t : alternatingGroup (Fin n),
      (conjugatesOf t).ncard = (conjugatesOf g).ncard := by
    intro g
    have hmem : (conjugatesOf g).ncard ∈ classSizes G := ⟨g, rfl⟩
    rw [hN] at hmem
    exact hmem
  have hdvd : ∀ s : S, ∃ t : alternatingGroup (Fin n),
      (conjugatesOf s).ncard ∣ (conjugatesOf t).ncard := by
    intro s
    obtain ⟨h, rfl⟩ := hf s
    obtain ⟨t, ht⟩ := hcls h
    exact ⟨t, ht ▸ section_class_dvd H hH S f hf h⟩
  have hSG : Nat.card S ∣ Nat.card G :=
    (Subgroup.card_dvd_of_surjective f hf).trans (Subgroup.card_subgroup_dvd_card H)
  have hbig : ∀ r : ℕ, r.Prime → r ≤ n → n < 2 * r → r ∣ Nat.card S := by
    intro r hr hrn hnr
    rcases (hmax r hr hrn).eq_or_lt with h | hrp
    · rw [h]; exact hd
    by_cases hex : ∀ x : G, orderOf x = p → ¬ r ∣ (conjugatesOf x).ncard
    · exact h3 n p r hn hp hpn hmax hr hrp hnr G hc hN hprimes hG hex H hH S f hf hd hnc
    push Not at hex
    obtain ⟨x, hx, hrx⟩ := hex
    rw [class_eq_index] at hrx
    refine section_prime hp hr hrp ?_ hG H hH S f hf hd x hx ?_ hrx
    · rintro ⟨k, hk⟩
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases k
        · have := hp.two_le; omega
        · have h5 : r ≠ 2 := by omega
          have o1 := hr.eq_two_or_odd'.resolve_left h5
          have o2 := hp.eq_two_or_odd'.resolve_left (by omega)
          obtain ⟨a, ha⟩ := o1; obtain ⟨b, hb⟩ := o2; omega
      · have := Nat.mul_le_mul_left r hk2
        omega
    · intro h
      obtain ⟨t, ht⟩ := hcls x
      rw [← class_eq_index, ← ht] at h
      apply sq_not_dvd_factorial hr hrn hnr
      have h6 : Nat.card (alternatingGroup (Fin n)) ∣ n.factorial := by
        have := (alternatingGroup (Fin n)).card_subgroup_dvd_card
        rwa [Nat.card_perm, Nat.card_fin] at this
      exact (h.trans (Dvd.intro _ (class_mul_centralizer t))).trans h6
  by_cases hs : 9 ≤ n ∧ n ≤ 12
  · exact h4 n p hs.1 hs.2 hp hpn hmax G hc hN hprimes hG H hH S f hf hd hnc hbig hdvd
  · exact h2 n (by omega) S hnc (fun r hr h => (hprimes r hr).mp (h.trans hSG)) hbig hdvd

end OMA.R_mo_209953_R1_H1_R1_H2_R1
