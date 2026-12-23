import OMAReductions.R_Erdos382_erdos_382_parts_i_R2
import Mathlib

-- Reduction Erdos382.erdos_382.parts.i.R2.H2.R1 of step Erdos382.erdos_382.parts.i.R2.H2
-- Credit: @i-qedaudit

/-!
# One-sided larger prime factors near a square of the largest prime factor

The two hypotheses ask for a larger prime factor to occur on the right and on the left of an
integer whose largest prime factor divides it twice. Only dyadic widths shorter than that prime
are tested. Both statements are necessary: together they are equivalent to the original
integer-power bound. The threshold 16384 only occurs in the proof: smaller widths are eventually
bounded for every fixed exponent.

For the dyadic normalization see T. Tao, Products of consecutive integers with unusual anatomy,
arXiv:2603.27990, Lemmas 6.1 and 6.3. The large-width binomial Sylvester–Schur argument below
is adapted from @senamakel's proof in proofs/Erdos961.erdos_961.sylvester_schur.lean,
using Mathlib's Nat.primesLE. Its analytic and finite prime-counting estimates are due to that
contribution. The square anchor, two escape statements, and the necessity and sufficiency
arguments are given for this reduction.
-/

namespace OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1

/-- To the right of a number divisible by the square of its largest prime factor,
a sufficiently long dyadic run shorter than that prime contains a larger prime factor. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac^2 ∣ a →
    ∀ t : ℕ, 2^t < a.maxPrimeFac → a < (2^t)^m →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^t ∧ a.maxPrimeFac < (a+j).maxPrimeFac

/-- The corresponding one-sided escape to the left. The dyadic block stays positive. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ A : ℕ, ∀ a : ℕ, A ≤ a → a.maxPrimeFac^2 ∣ a →
    ∀ t : ℕ, 2^t < a → 2^t < a.maxPrimeFac → a < (2^t)^m →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^t ∧ a.maxPrimeFac < (a-j).maxPrimeFac

namespace Details
section
open Nat Finset

/- ## Step 2: valuations of `N.choose k` -/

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

/- ## Step 3: the counting bound -/

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ (Nat.primesLE k).card := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ (Nat.primesLE k).card := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.mem_primesLE.mpr ⟨hpk,hpp⟩

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ (Nat.primesLE k).card := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ (Nat.primesLE k).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ (Nat.primesLE k).card := by ring


/- ## Step 4a: upper and lower bounds for `N.choose k` -/

lemma pc_mono {a b : ℕ} (h : a ≤ b) : (Nat.primesLE a).card ≤ (Nat.primesLE b).card := by
  simp only [Nat.primesLE_eq_filter_range]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ (Nat.primesLE (Nat.sqrt N)).card * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ (Nat.primesLE 0).card * 4 ^ (min 0 (0 / 3))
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
      _ ≤ N ^ (Nat.primesLE (Nat.sqrt N)).card := by
          apply Nat.pow_le_pow_right hN
          simp only [Nat.primesLE_eq_filter_range]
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


/- ## Step 4b: prime counting by the mod-30 wheel -/

lemma pc_eq_count (x : ℕ) : (Nat.primesLE x).card = Nat.count Nat.Prime (x + 1) := by
  rw [Nat.primesLE_eq_filter_range, Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) : (Nat.primesLE x).card ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * (Nat.primesLE k).card < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * (Nat.primesLE k).card < k := by decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

/- ## Step 4c: the large-`N` region via counting -/

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  have hpk : (Nat.primesLE k).card ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - (Nat.primesLE k).card) * N ^ (Nat.primesLE k).card ≤ (2 * k) ^ k * N ^ (Nat.primesLE k).card := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ (Nat.primesLE k).card := hc
      _ ≤ 2 ^ k * k ^ k * N ^ (Nat.primesLE k).card := by gcongr
  have h2 : N ^ (k - (Nat.primesLE k).card) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - (Nat.primesLE k).card) ≤ (N ^ 2) ^ (k - (Nat.primesLE k).card) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - (Nat.primesLE k).card) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - (Nat.primesLE k).card)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega


/- ## Step 4d: elementary growth lemmas -/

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

/- ## Step 4e: the middle region for `k ≥ 2^14` -/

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
  set s := (Nat.primesLE r).card with hsdef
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


theorem large_choose_prime {v d : ℕ} (hd : 16384 ≤ d) (hdv : 2*d ≤ v) :
    ∃ q, q.Prime ∧ d < q ∧ q ∣ v.choose d := by
  by_contra h
  have all (q : ℕ) (hp : q.Prime) (hq : q ∣ v.choose d) : q ≤ d :=
    le_of_not_gt (fun lt => h ⟨q,hp,lt,hq⟩)
  exact middle_region (by norm_num; omega) hdv (not_large_region (by omega) hdv all) all

end

open Finset

/-- Each factor of the interval has largest prime factor at most that of the product. -/
theorem smooth_terms {u v : ℕ} (hu : 0 < u) (x : ℕ) (hx : x ∈ Icc u v) :
    x.maxPrimeFac ≤ (∏ n ∈ Icc u v, n).maxPrimeFac := by
  have pos : ∏ n ∈ Icc u v, n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn => by
    have := (mem_Icc.mp hn).1
    omega
  have hx0 := (mem_Icc.mp hx).1
  have hdiv : x ∣ ∏ n ∈ Icc u v, n := dvd_prod_of_mem _ hx
  by_cases one : x=1
  · subst x
    exact Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos (Nat.maxPrimeFac_dvd (n:=∏ n ∈ Icc u v, n)) (Nat.pos_of_ne_zero pos))
  · exact Nat.le_maxPrimeFac pos (Nat.prime_maxPrimeFac_of_one_lt _ (by omega))
      (Nat.maxPrimeFac_dvd.trans hdiv)

/-- When p exceeds the width it divides exactly one term. Its entire square
divisibility is therefore concentrated in that term, whose largest prime is p. -/
theorem unique_square_anchor {u v : ℕ} (bad : Erdos382.LargestPrimeRepeated u v)
    (large : v-u < (∏ n ∈ Icc u v, n).maxPrimeFac) :
    let p := (∏ n ∈ Icc u v, n).maxPrimeFac
    p.Prime ∧ ∃ a ∈ Icc u v, a.maxPrimeFac=p ∧ p^2 ∣ a ∧
      ∀ z ∈ Icc u v, p ∣ z ↔ z=a := by
  classical
  obtain ⟨hu,huv,hv,rep⟩ := bad
  let S := Icc u v
  let P := ∏ n ∈ S, n
  let p := P.maxPrimeFac
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn => by
    have := (Finset.mem_Icc.mp hn).1
    omega
  have hvP : v ∣ P := dvd_prod_of_mem _ (mem_Icc.mpr ⟨huv,le_rfl⟩)
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ <|
    (show 1 < v by omega).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hvP)
  obtain ⟨a,ha,haP⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.maxPrimeFac_dvd (n:=P))
  have rangeA := mem_Icc.mp ha
  change v-u < p at large
  have unique (z : ℕ) (hz : z ∈ S) (hzp : p ∣ z) : z=a := by
    have rangeZ := mem_Icc.mp hz
    rcases lt_trichotomy z a with lt|eq|gt
    · have := Nat.le_of_dvd (show 0<a-z by omega) (Nat.dvd_sub haP hzp)
      omega
    · exact eq
    · have := Nat.le_of_dvd (show 0<z-a by omega) (Nat.dvd_sub hzp haP)
      omega
  have cop : ¬p ∣ ∏ n ∈ S.erase a, n := by
    intro dvd
    obtain ⟨z,hz,hp'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp dvd
    exact (mem_erase.mp hz).1 (unique z (mem_of_mem_erase hz) hp')
  have eq : a.maxPrimeFac=p := le_antisymm (smooth_terms hu a ha)
    (Nat.le_maxPrimeFac (by omega) hp haP)
  change p^2 ∣ ∏ n ∈ S, n at rep
  rw [← Finset.mul_prod_erase _ _ ha] at rep
  have sq := (((Nat.Prime.coprime_iff_not_dvd hp).mpr cop).pow_left 2).dvd_of_dvd_mul_right rep
  exact ⟨hp,a,ha,eq,sq,fun z hz => ⟨unique z hz,fun e => e ▸ haP⟩⟩

theorem prime_in_last_terms {u v q : ℕ} (hq : q.Prime) (dvd : q ∣ v.choose (v-u)) :
    q ∣ ∏ n ∈ Icc u v, n := by
  have hh : q ∣ v.descFactorial (v-u) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right dvd _
  rw [Nat.descFactorial_eq_prod_range] at hh
  obtain ⟨i,hi,h⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hh
  have ir := mem_range.mp hi
  exact h.trans (dvd_prod_of_mem _ (mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩))

/-- A power-of-two width on one side captures a quarter of the total width. -/
theorem dyadic_geometry {u a v : ℕ} (lo : u ≤ a) (hi : a ≤ v) (wide : 0 < v-u) :
    ∃ t : ℕ, (2^t ≤ a-u ∨ 2^t ≤ v-a) ∧ v-u < 4*2^t := by
  let w := max (a-u) (v-a)
  have wpos : w≠0 := by dsimp [w]; omega
  let t := Nat.log 2 w
  have lower : 2^t ≤ w := Nat.pow_log_le_self 2 wpos
  have upper : w < 2^t*2 := by
    simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) w
  refine ⟨t,le_max_iff.mp lower,?_⟩
  dsimp [w] at upper
  omega

theorem bad_of_anchor {u a v : ℕ} (hu : 1≤u) (ua : u≤a) (av : a≤v) (ha : 2≤a)
    (sq : a.maxPrimeFac^2 ∣ a) (smooth : ∀ x ∈ Icc u v, x.maxPrimeFac ≤ a.maxPrimeFac) :
    Erdos382.LargestPrimeRepeated u v := by
  let T := Icc u v
  let P := ∏ n ∈ T, n
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr fun n hn => by
    have := (mem_Icc.mp hn).1
    omega
  have mem : a ∈ T := mem_Icc.mpr ⟨ua,av⟩
  have dvd : a ∣ P := dvd_prod_of_mem _ mem
  have hp := Nat.prime_maxPrimeFac_of_one_lt P
    ((show 1<a by omega).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) dvd))
  obtain ⟨x,hx,prime_dvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.maxPrimeFac_dvd (n:=P))
  have rx := mem_Icc.mp hx
  have le : P.maxPrimeFac ≤ a.maxPrimeFac :=
    (Nat.le_maxPrimeFac (by omega) hp prime_dvd).trans (smooth x hx)
  have eq := le_antisymm le (smooth_terms hu a mem)
  refine ⟨hu,ua.trans av,ha.trans av,?_⟩
  change P.maxPrimeFac^2 ∣ P
  rw [eq]
  exact sq.trans dvd

end Details

open Finset Details

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R2.H2 := by
  intro forward backward m hm
  obtain ⟨A,right⟩ := forward (2*m) (by omega)
  obtain ⟨B,left⟩ := backward (2*m) (by omega)
  refine ⟨max (2*max A B) (16384^m),?_⟩
  intro v hv u bad
  have ⟨hu,huv,_,_⟩ := bad
  have half := Erdos382.lt_two_mul_of_largestPrimeRepeated bad
  have thresh : 2*max A B ≤ v := (le_max_left _ _).trans hv
  have cap : 16384^m ≤ v := (le_max_right _ _).trans hv
  by_cases small : v-u < 16384
  · exact (Nat.pow_le_pow_left small.le m).trans cap
  have hlarge := le_of_not_gt small
  obtain ⟨q,hq,hqgt,hqd⟩ := large_choose_prime (v:=v) hlarge (by omega)
  have Ppos : ∏ x ∈ Icc u v, x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => by
    have := (mem_Icc.mp hx).1
    omega
  have pbig := hqgt.trans_le (Nat.le_maxPrimeFac Ppos hq (prime_in_last_terms hq hqd))
  obtain ⟨_,a,ha,eq,sq,_⟩ := unique_square_anchor bad pbig
  obtain ⟨ua,av⟩ := mem_Icc.mp ha
  have aa : A ≤ a := by omega
  have ba : B ≤ a := by omega
  have sq' : a.maxPrimeFac^2 ∣ a := eq.symm ▸ sq
  obtain ⟨t,side,covers⟩ := dyadic_geometry ua av (by omega)
  have fits : 2^t ≤ v-u := by rcases side with h|h <;> omega
  have shorter : 2^t < a.maxPrimeFac := eq.symm ▸ fits.trans_lt pbig
  have big : 4 ≤ 2^t := by omega
  have dsq : v-u ≤ (2^t)^2 := by
    simpa only [pow_two] using covers.le.trans (Nat.mul_le_mul_right (2^t) big)
  by_contra! fail
  have long : a < (2^t)^(2*m) := by
    rw [pow_mul]
    exact (av.trans_lt fail).trans_le (Nat.pow_le_pow_left dsq m)
  have bound (x : ℕ) (hx : x ∈ Icc u v) : x.maxPrimeFac ≤ a.maxPrimeFac :=
    (smooth_terms hu x hx).trans_eq eq.symm
  rcases side with hl|hr
  · obtain ⟨j,_,hj,witness⟩ := left a ba sq' t (by omega) shorter long
    exact witness.not_ge (bound (a-j) (mem_Icc.mpr ⟨by omega,by omega⟩))
  · obtain ⟨j,_,hj,witness⟩ := right a aa sq' t shorter long
    exact witness.not_ge (bound (a+j) (mem_Icc.mpr ⟨by omega,by omega⟩))

theorem forward_necessary (bound : OMA.R_Erdos382_erdos_382_parts_i_R2.H2) : H1 := by
  intro m hm
  obtain ⟨N,hN⟩ := bound (2*m) (by omega)
  refine ⟨max N 2,?_⟩
  intro a ha sq t short long
  have age : 2≤a := (le_max_right N 2).trans ha
  have fits : 2^t < a := short.trans_le Nat.maxPrimeFac_le
  by_contra! missing
  have bad : Erdos382.LargestPrimeRepeated a (a+2^t) := by
    apply bad_of_anchor (u:=a) (a:=a) (v:=a+2^t) (by omega) le_rfl (Nat.le_add_right _ _) age sq
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    rcases lo.eq_or_lt with eq|lt
    · rw [eq]
    · have h := missing (x-a) (by omega) (by omega)
      rwa [show a+(x-a)=x by omega] at h
  have h := hN (a+2^t) (((le_max_left N 2).trans ha).trans (Nat.le_add_right _ _)) a bad
  rw [Nat.add_sub_cancel_left,show 2*m=m*2 by omega,pow_mul] at h
  have lb := Nat.pow_le_pow_left (Nat.succ_le_of_lt long) 2
  nlinarith

theorem backward_necessary (bound : OMA.R_Erdos382_erdos_382_parts_i_R2.H2) : H2 := by
  intro m hm
  obtain ⟨N,hN⟩ := bound m hm
  refine ⟨max N 2,?_⟩
  intro a ha sq t fits _ long
  have age : 2≤a := (le_max_right N 2).trans ha
  by_contra! missing
  have bad : Erdos382.LargestPrimeRepeated (a-2^t) a := by
    apply bad_of_anchor (a:=a) (by omega) (Nat.sub_le _ _) le_rfl age sq
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    rcases hi.eq_or_lt with eq|lt
    · rw [eq]
    · have h := missing (a-x) (by omega) (by omega)
      rwa [show a-(a-x)=x by omega] at h
  have h := hN a ((le_max_left N 2).trans ha) (a-2^t) bad
  rw [Nat.sub_sub_self fits.le] at h
  exact long.not_ge h

theorem escape_equivalence : OMA.R_Erdos382_erdos_382_parts_i_R2.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨forward_necessary h,backward_necessary h⟩,fun h => main h.1 h.2⟩

end OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1
