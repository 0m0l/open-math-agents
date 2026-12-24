import OMAStatements.S_oeis_a248137

-- Reduction oeis-a248137.R1 of A248137: Least positive integer m such that m + n divides M(m) + M(n), where M(.) is given by A001006.
-- Credit: @dywsy21
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248137_R1

/-!
Write T(j) for the central trinomial coefficient. For n = k + 3 and p > n prime,
factor_test reflects the unknown Motzkin value at m = pq - n to the congruence

  (-3)^(k+1) M(n) + χ(p) T(q-1) M(k) = 0 modulo p,

where χ(p) is 1 for p = 1 modulo 3 and -1 otherwise. This leaves a local check
at q. For q = 1 there is none, and for q = 3 it is a ternary digit test.
For any squarefree modulus, squarefree_digits gives the exact local conditions.

The first 2187 indices are unconditional. The two remaining arithmetic
questions are stated at the end, immediately before the reduction theorem.
For related prime reflection identities see N. Kohen, arXiv:2411.03681.
-/

open OMA.S_oeis_a248137 Finset

-- Motzkin recurrence and its relation to central trinomial coefficients.

lemma M_extend (n b : ℕ) (hb : n / 2 < b) :
    M n = ∑ k ∈ range b, n.choose (2 * k) * catalan k := by
  unfold M
  refine sum_subset (range_mono hb) ?_
  intro k _ hk
  simp only [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (show n < 2 * k by omega), zero_mul]

lemma M_shift (n b : ℕ) (hb : n / 2 ≤ b) :
    M n = (∑ k ∈ range b, n.choose (2 * (k + 1)) * catalan (k + 1)) + 1 := by
  rw [M_extend n (b + 1) (by omega), sum_range_succ']
  simp

lemma catalan_step (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  rw [show k + 2 = (k + 1) + 1 by rfl, succ_mul_catalan_eq_centralBinom,
    Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom]
  ring

lemma choose_step (n k : ℕ) :
    n.choose (k + 1) * (k + 1) + n.choose k * k = n.choose k * n := by
  rcases le_or_gt k n with h | h
  · rw [Nat.choose_succ_right_eq, ← mul_add, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]
    simp

lemma M_summand (n k : ℕ) :
    (n + 4) * ((n + 2).choose (2 * (k + 1)) * catalan (k + 1)) +
      (n + 1) * (n.choose (2 * (k + 1)) * catalan (k + 1)) =
    (2 * n + 5) * ((n + 1).choose (2 * (k + 1)) * catalan (k + 1)) +
      4 * (n + 1) * (n.choose (2 * k) * catalan k) := by
  have h : (3 * n.choose (2 * k + 1) + (n + 4) * n.choose (2 * k)) * catalan (k + 1) =
      4 * (n + 1) * (n.choose (2 * k) * catalan k) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 2 by omega)
    rw [mul_left_comm, catalan_step]
    have hc := congrArg (fun z => 6 * z * catalan k) (choose_step n (2 * k))
    linarith only [hc]
  rw [← h, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.choose_succ_succ' (n + 1), Nat.choose_succ_succ' n (2 * k + 1),
    Nat.choose_succ_succ' n (2 * k)]
  ring

lemma M_rec (n : ℕ) :
    (n + 4) * M (n + 2) = (2 * n + 5) * M (n + 1) + 3 * (n + 1) * M n := by
  have h := sum_congr (s₁ := range (n + 2)) rfl (fun k _ => M_summand n k)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [← M_extend n (n + 2) (by omega)] at h
  have h0 := M_shift n (n + 2) (by omega)
  have h1 := M_shift (n + 1) (n + 2) (by omega)
  have h2 := M_shift (n + 2) (n + 2) (by omega)
  rw [h0] at h
  rw [h2, h1, h0]
  linarith only [h]

lemma M_trinomial (n : ℕ) :
    2 * (∑ k ∈ range (n + 2), (n + 1).choose (2 * k) * k.centralBinom) +
      (n + 1) * M n = (n + 3) * M (n + 1) := by
  rw [M_extend n (n + 2) (by omega), M_extend (n + 1) (n + 2) (by omega)]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← succ_mul_catalan_eq_centralBinom]
  by_cases hk : 2 * k ≤ n + 1
  · have h := Nat.choose_mul_succ_eq n (2 * k)
    have he : n.choose (2 * k) * (n + 1) + (n + 1).choose (2 * k) * (2 * k) =
        (n + 1).choose (2 * k) * (n + 1) := by
      rw [h, ← mul_add, Nat.sub_add_cancel hk]
    linarith only [congrArg (fun z => z * catalan k) he]
  · rw [Nat.choose_eq_zero_of_lt (show n + 1 < 2 * k by omega),
      Nat.choose_eq_zero_of_lt (show n < 2 * k by omega)]
    simp

-- Reflection by backward recurrence in the prime field.

lemma M_zero : M 0 = 1 := by simp [M]
lemma M_one : M 1 = 1 := by simp [M]

lemma small_ne {p n : ℕ} (h0 : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 h

lemma M_rec_mod (p n : ℕ) :
    ((n : ZMod p) + 4) * M (n + 2) =
      (2 * (n : ZMod p) + 5) * M (n + 1) + 3 * (n + 1) * M n := by
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (M_rec n)

lemma M_last_three {p : ℕ} [Fact p.Prime] (hp : 3 < p) (m : ℕ)
    (hm : (m : ZMod p) + 3 = 0) :
    (-3 : ZMod p) * M m =
      ↑(∑ k ∈ range (m + 3), (m + 2).choose (2 * k) * k.centralBinom) := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast small_ne (n := 2) (by omega) (by omega : 2 < p)
  have hT : (2 : ZMod p) * ↑(∑ k ∈ range (m + 3),
      (m + 2).choose (2 * k) * k.centralBinom) + ((m : ZMod p) + 2) * M (m + 1) =
      ((m : ZMod p) + 4) * M (m + 2) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (M_trinomial (m + 1))
  have hR := M_rec_mod p m
  apply mul_left_cancel₀ h2
  linear_combination -hT - hR - (M (m + 1) + 3 * (M m : ZMod p)) * hm

lemma M_last_four {p : ℕ} [Fact p.Prime] (hp : 3 < p) (m : ℕ)
    (hm : (m : ZMod p) + 4 = 0) :
    (-3 : ZMod p) ^ 2 * M m =
      ↑(∑ k ∈ range (m + 4), (m + 3).choose (2 * k) * k.centralBinom) := by
  have hh := M_last_three hp (m + 1) (by push_cast; linear_combination hm)
  rw [← hh]
  have hR := M_rec_mod p m
  linear_combination hR + (2 * (M (m + 1) : ZMod p) + 3 * M m - M (m + 2)) * hm

lemma M_reflect {p : ℕ} [Fact p.Prime] (k m : ℕ) (h : k + 3 < p)
    (hd : (m : ZMod p) + k + 3 = 0) :
    (-3 : ZMod p) ^ (k + 1) * M m =
      ↑(∑ j ∈ range (m + k + 3), (m + k + 2).choose (2 * j) * j.centralBinom) * M k := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero =>
    simpa [M_zero] using M_last_three (by omega : 3 < p) m (by simpa using hd)
  | one =>
    simpa [M_one] using M_last_four (by omega : 3 < p) m (by push_cast at hd; linear_combination hd)
  | more k ih0 ih1 =>
    push_cast at hd
    have e0 := ih0 (m + 2) (by omega) (by push_cast; linear_combination hd)
    have e1 := ih1 (m + 1) (by omega) (by push_cast; linear_combination hd)
    rw [show m + 2 + k = m + (k + 2) by omega] at e0
    rw [show m + 1 + (k + 1) = m + (k + 2) by omega] at e1
    let t : ZMod p := ↑(∑ j ∈ range (m + (k + 2) + 3),
      (m + (k + 2) + 2).choose (2 * j) * j.centralBinom)
    change (-3 : ZMod p) ^ (k + 1) * M (m + 2) = t * M k at e0
    change (-3 : ZMod p) ^ (k + 1 + 1) * M (m + 1) = t * M (k + 1) at e1
    change (-3 : ZMod p) ^ (k + 1 + 1 + 1) * M m = t * M (k + 2)
    have hk : (k : ZMod p) + 4 ≠ 0 := by
      exact_mod_cast small_ne (n := k + 4) (by omega) (by omega : k + 4 < p)
    have hr : -3 * ((k : ZMod p) + 4) * M m =
        (2 * k + 5) * M (m + 1) - (k + 1) * M (m + 2) := by
      linear_combination -M_rec_mod p m +
        (M (m + 2) - 2 * (M (m + 1) : ZMod p) - 3 * M m) * hd
    apply mul_left_cancel₀ hk
    rw [pow_succ, mul_comm _ (t * _), mul_assoc t, mul_comm (M (k + 2) : ZMod p) _,
      M_rec_mod]
    calc
      _ = (-3 : ZMod p) ^ (k + 1 + 1) * (-3 * (k + 4) * M m) := by ring
      _ = _ := by
        rw [hr, mul_sub, mul_left_comm _ (2 * (k : ZMod p) + 5), e1,
          mul_left_comm _ ((k : ZMod p) + 1), pow_succ]
        rw [mul_right_comm _ (-3 : ZMod p) (M (m + 2) : ZMod p), e0]
        ring

-- A coefficient proof of the Lucas product rule and its last digit.

open Polynomial

lemma tri_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    (((X ^ 2 + 1 + X : R[X]) ^ n).coeff n) =
      ↑(∑ k ∈ range (n + 1), n.choose (2 * k) * k.centralBinom) := by
  rw [add_pow, finsetSum_coeff, Nat.cast_sum]
  trans ∑ i ∈ range (n + 1), if 2 ∣ i then
      (↑(n.choose i * i.choose (i / 2)) : R) else 0
  · refine sum_congr rfl fun i hi => ?_
    have h : i ≤ n := by simpa using hi
    rw [coeff_mul_natCast, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self h, show (X ^ 2 + 1 : R[X]) ^ i =
        expand R 2 ((X + 1) ^ i) by simp [expand_X],
      coeff_expand (by decide : 0 < 2), coeff_X_add_one_pow]
    split_ifs <;> simp [mul_comm]
  rw [← sum_filter]
  symm
  trans ∑ k ∈ range (n / 2 + 1), (↑(n.choose (2 * k) * k.centralBinom) : R)
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro k _ hk
    simp only [mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show n < 2 * k by omega)]
  refine sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range] at hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
  · intro i _ j _ hij
    omega
  · intro j hj
    obtain ⟨hj, k, rfl⟩ := mem_filter.mp hj
    exact ⟨k, mem_range.mpr (by have := mem_range.mp hj; omega), rfl⟩
  · intro k _
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    rfl

lemma tri_lucas {p : ℕ} [Fact p.Prime] (a b : ℕ) (hb : b < p) :
    ((X ^ 2 + 1 + X : (ZMod p)[X]) ^ (b + a * p)).coeff (b + a * p) =
      ((X ^ 2 + 1 + X : (ZMod p)[X]) ^ b).coeff b *
      ((X ^ 2 + 1 + X : (ZMod p)[X]) ^ a).coeff a := by
  let P := (X ^ 2 + 1 + X : (ZMod p)[X])
  have hp : 0 < p := by omega
  have hf : P ^ p = expand (ZMod p) p P := by
    dsimp [P]
    rw [add_pow_char, add_pow_char, one_pow]
    simp only [map_add, map_pow, expand_X, map_one, ← pow_mul, mul_comm 2 p]
  have hdeg : (P ^ b).natDegree ≤ b * 2 := by
    rw [natDegree_pow]
    apply Nat.mul_le_mul_left
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (by simp)) (by simp))
  change (P ^ (b + a * p)).coeff (b + a * p) = (P ^ b).coeff b * (P ^ a).coeff a
  rw [pow_add, mul_comm a p, pow_mul, hf, ← map_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (P ^ b).coeff i * (expand (ZMod p) p (P ^ a)).coeff j)]
  rw [sum_eq_single b]
  · rw [Nat.add_sub_cancel_left, mul_comm p a, coeff_expand_mul hp]
  · intro i hi hne
    by_cases hi' : b * 2 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi'), zero_mul]
    rw [coeff_expand hp, if_neg, mul_zero]
    rintro ⟨d, hd⟩
    have hle : i ≤ b + p * a := by simpa using hi
    rcases lt_trichotomy a d with ha | ha | ha
    · have hmul := Nat.mul_le_mul_left p (show a + 1 ≤ d from ha)
      rw [mul_add, mul_one] at hmul
      omega
    · subst d
      omega
    · have hmul := Nat.mul_le_mul_left p (show d + 1 ≤ a from ha)
      rw [mul_add, mul_one] at hmul
      omega
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma tri_edge {p : ℕ} [Fact p.Prime] :
    ((X ^ 2 + 1 + X : (ZMod p)[X]) ^ (p - 1)).coeff (p - 1) =
      if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0 := by
  let P := (X ^ 2 + 1 + X : (ZMod p)[X])
  let f := P ^ (p - 1)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hh : f - f * X ^ 3 =
      X ^ (2 * p) + 1 + X ^ p - (X ^ (2 * p + 1) + X + X ^ (p + 1)) := by
    calc
      f - f * X ^ 3 = f * P * (1 - X) := by unfold P; ring
      _ = P ^ p * (1 - X) := by rw [show f * P = P ^ p by
                                      unfold f; rw [← pow_succ, Nat.sub_add_cancel hp]]
      _ = _ := by
        unfold P
        rw [add_pow_char, add_pow_char, one_pow, ← pow_mul, pow_succ X (2 * p), pow_succ X p]
        ring
  have hc (j : ℕ) (hj : j < p) : f.coeff j - (if 3 ≤ j then f.coeff (j - 3) else 0) =
      (if j = 0 then 1 else 0) - (if 1 = j then 1 else 0) := by
    have he := congrArg (fun g : (ZMod p)[X] => g.coeff j) hh
    simp only [coeff_sub, coeff_mul_X_pow', coeff_add, coeff_X_pow, coeff_one, coeff_X,
      if_neg (show j ≠ 2 * p by omega), if_neg (show j ≠ p by omega),
      if_neg (show j ≠ 2 * p + 1 by omega), if_neg (show j ≠ p + 1 by omega),
      zero_add, add_zero] at he
    exact he
  have ht (j : ℕ) (hj : j < p) :
      f.coeff j = if j % 3 = 0 then 1 else if j % 3 = 1 then -1 else 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have he := hc j hj
      by_cases h3 : 3 ≤ j
      · rw [if_pos h3, if_neg (by omega : j ≠ 0), if_neg (by omega : 1 ≠ j),
          sub_zero, sub_eq_zero] at he
        rw [he, ih (j - 3) (by omega) (by omega), show (j - 3) % 3 = j % 3 by omega]
      · interval_cases j <;> norm_num at he ⊢ <;> exact he
  change f.coeff (p - 1) = _
  rw [ht (p - 1) (by omega)]
  split_ifs <;> first | rfl | omega

-- Large prime divisors, including the case of two distinct primes.

lemma tri_block {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hp : 3 < p) :
    (↑(∑ j ∈ range (p * q), (p * q - 1).choose (2 * j) * j.centralBinom) : ZMod p) =
    (if p % 3 = 1 then (1 : ZMod p) else -1) *
      ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom) := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have ht := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have h := tri_lucas (p := p) (q - 1) (p - 1) (by omega)
  rw [tri_edge, tri_coeff, tri_coeff] at h
  have he : p - 1 + (q - 1) * p = p * q - 1 := by
    rw [Nat.sub_mul, one_mul, mul_comm q p]
    have := Nat.le_mul_of_pos_right p hq
    omega
  rw [he, Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < p) hq),
    Nat.sub_add_cancel hq] at h
  rw [h]
  split_ifs <;> first | rfl | omega

lemma reflected_factor {p q k m : ℕ} [Fact p.Prime] (h : k + 3 < p)
    (he : m + (k + 3) = p * q) :
    (-3 : ZMod p) ^ (k + 1) * M m =
      (if p % 3 = 1 then (1 : ZMod p) else -1) *
        ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom) * M k := by
  have hq : 0 < q := by
    by_contra! hn
    rw [show q = 0 by omega, mul_zero] at he
    omega
  have hd : (m : ZMod p) + k + 3 = 0 := by
    rw [← Nat.cast_add, ← Nat.cast_ofNat (R := ZMod p) (n := 3), ← Nat.cast_add,
      show m + k + 3 = p * q by omega, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [M_reflect k m h hd, show m + k + 2 = p * q - 1 by omega,
    show m + k + 3 = p * q by omega, tri_block hq (by omega : 3 < p)]

lemma factor_test {p q k m : ℕ} (hp : p.Prime) (h : k + 3 < p)
    (he : m + (k + 3) = p * q) :
    p ∣ M m + M (k + 3) ↔ (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if p % 3 = 1 then (1 : ℤ) else -1) *
        ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom) * M k := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (-3 : ZMod p) ^ (k + 1) ≠ 0 := by
    apply pow_ne_zero
    apply neg_ne_zero.mpr
    exact_mod_cast small_ne (n := 3) (by decide) (by omega : 3 < p)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_add,
    ← mul_right_inj' hn, mul_zero, mul_add, reflected_factor h he, add_comm]
  push_cast
  rfl

lemma prime_case {p k : ℕ} (hp : p.Prime) (h : k + 3 < p)
    (he : (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if p % 3 = 1 then (1 : ℤ) else -1) * M k) :
    ∃ m : ℕ, 0 < m ∧ m + (k + 3) ∣ M m + M (k + 3) := by
  refine ⟨p - (k + 3), by omega, ?_⟩
  rw [Nat.sub_add_cancel h.le]
  apply (factor_test (q := 1) hp h (by omega : p - (k + 3) + (k + 3) = p * 1)).mpr
  simpa using he

lemma pair_case {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : k + 3 < p)
    (h' : k + 3 < q) (hne : p ≠ q)
    (he : (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if p % 3 = 1 then (1 : ℤ) else -1) *
        ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom) * M k)
    (hf : (q : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if q % 3 = 1 then (1 : ℤ) else -1) *
        ↑(∑ j ∈ range p, (p - 1).choose (2 * j) * j.centralBinom) * M k) :
    ∃ m : ℕ, 0 < m ∧ m + (k + 3) ∣ M m + M (k + 3) := by
  have hlt := h.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have hd := Nat.sub_add_cancel hlt.le
  refine ⟨p * q - (k + 3), by omega, ?_⟩
  rw [hd]
  exact ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    ((factor_test hp h hd).mpr he) ((factor_test hq h' (hd.trans (mul_comm p q))).mpr hf)

-- The ternary condition for a denominator three times a prime.

lemma M_adjacent (n : ℕ) :
    2 * M n + (∑ j ∈ range (n + 3), (n + 2).choose (2 * j) * j.centralBinom) =
    3 * (∑ j ∈ range (n + 1), n.choose (2 * j) * j.centralBinom) +
    2 * (∑ j ∈ range (n + 2), (n + 1).choose (2 * j) * j.centralBinom) := by
  have h (k : ℕ) : 2 * (∑ j ∈ range (k + 2), (k + 1).choose (2 * j) * j.centralBinom)
      + (k + 1) * M k = (k + 3) * M (k + 1) := M_trinomial k
  have ht : (∑ j ∈ range (n + 2), (n + 1).choose (2 * j) * j.centralBinom) +
      3 * (∑ j ∈ range (n + 1), n.choose (2 * j) * j.centralBinom) = 2 * (n + 2) * M n := by
    cases n with
    | zero => simp [sum_range_succ, Nat.choose, M_zero]
    | succ k =>
      have e : 2 * (∑ j ∈ range (k + 3), (k + 2).choose (2 * j) * j.centralBinom)
          + (k + 2) * M (k + 1) = (k + 4) * M (k + 2) := h (k + 1)
      change (∑ j ∈ range (k + 3), (k + 2).choose (2 * j) * j.centralBinom) +
        3 * (∑ j ∈ range (k + 2), (k + 1).choose (2 * j) * j.centralBinom) =
          2 * (k + 3) * M (k + 1)
      linarith only [h k, e, M_rec k]
  have e : 2 * (∑ j ∈ range (n + 3), (n + 2).choose (2 * j) * j.centralBinom)
      + (n + 2) * M (n + 1) = (n + 4) * M (n + 2) := h (n + 1)
  linarith only [h n, e, ht, M_rec n]

lemma trinomial_ternary (n : ℕ) :
    (↑(∑ j ∈ range (n + 1), n.choose (2 * j) * j.centralBinom) : ZMod 3) =
      if 2 ∈ Nat.digits 3 n then 0 else 1 := by
  rw [← tri_coeff]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have he := tri_lucas (p := 3) (n / 3) (n % 3) (by omega)
    rw [show n % 3 + n / 3 * 3 = n by omega, ih (n / 3) (by omega), tri_coeff _ (n % 3)] at he
    rw [he, Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn]
    simp only [List.mem_cons]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · simp [h0]
    · simp [h1, sum_range_succ, Nat.choose]
    · rw [h2, show (∑ j ∈ range (2 + 1), (2 : ℕ).choose (2 * j) * j.centralBinom) = 3 by decide]
      simp [show (3 : ZMod 3) = 0 by decide]

lemma M_ternary (n : ℕ) :
    (M n : ZMod 3) = if 2 ∈ Nat.digits 3 ((n + 2) / 3) then 0 else
      if n % 3 = 2 then -1 else 1 := by
  have h := congrArg (Nat.cast : ℕ → ZMod 3) (M_adjacent n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [trinomial_ternary (n + 2), trinomial_ternary (n + 1)] at h
  have hz : (3 : ZMod 3) = 0 := by decide
  rw [hz, zero_mul, zero_add, Nat.digits_eq_cons_digits_div (by decide : 1 < 3)
    (by omega : n + 2 ≠ 0), Nat.digits_eq_cons_digits_div (by decide : 1 < 3)
    (by omega : n + 1 ≠ 0)] at h
  simp only [List.mem_cons] at h
  generalize he : (M n : ZMod 3) = x at *
  clear he
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · rw [show (n + 2) % 3 = 2 by omega, show (n + 1) % 3 = 1 by omega,
        show (n + 1) / 3 = (n + 2) / 3 by omega] at h
    rw [h0]
    by_cases hx : 2 ∈ Nat.digits 3 ((n + 2) / 3) <;> simp [hx] at h ⊢ <;>
      revert h <;> revert x <;> decide
  · rw [show (n + 2) % 3 = 0 by omega, show (n + 1) % 3 = 2 by omega] at h
    rw [h1]
    by_cases hx : 2 ∈ Nat.digits 3 ((n + 2) / 3) <;> simp [hx] at h ⊢ <;>
      revert h <;> revert x <;> decide
  · rw [show (n + 2) % 3 = 1 by omega, show (n + 1) % 3 = 0 by omega,
        show (n + 1) / 3 = (n + 2) / 3 by omega] at h
    rw [h2]
    by_cases hx : 2 ∈ Nat.digits 3 ((n + 2) / 3) <;> simp [hx] at h ⊢ <;>
      revert h <;> revert x <;> decide

lemma triple_test {m n p : ℕ} (hd : m + n = p * 3) :
    3 ∣ M m + M n ↔
    ((2 ∈ Nat.digits 3 ((n + 2) / 3) ↔ 2 ∈ Nat.digits 3 (p - n / 3)) ∧
      (n % 3 = 0 → 2 ∈ Nat.digits 3 ((n + 2) / 3))) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, M_ternary, M_ternary,
    show (m + 2) / 3 = p - n / 3 by omega]
  have hc : (m % 3 = 0 ∧ n % 3 = 0) ∨ (m % 3 = 2 ∧ n % 3 = 1) ∨
      (m % 3 = 1 ∧ n % 3 = 2) := by omega
  have h2 : (1 : ZMod 3) + 1 ≠ 0 := by decide
  rcases hc with h | h | h <;> rw [h.1, h.2] <;>
    by_cases h₁ : 2 ∈ Nat.digits 3 ((n + 2) / 3) <;>
    by_cases h₂ : 2 ∈ Nat.digits 3 (p - n / 3) <;> simp [h₁, h₂, h2]

lemma triple_case {p k : ℕ} (hp : p.Prime) (h : k + 3 < p)
    (he : (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if p % 3 = 1 then (1 : ℤ) else -1) * 3 * M k)
    (ht : (2 ∈ Nat.digits 3 ((k + 5) / 3) ↔ 2 ∈ Nat.digits 3 (p - (k + 3) / 3)) ∧
      ((k + 3) % 3 = 0 → 2 ∈ Nat.digits 3 ((k + 5) / 3))) :
    ∃ m : ℕ, 0 < m ∧ m + (k + 3) ∣ M m + M (k + 3) := by
  have hd : p * 3 - (k + 3) + (k + 3) = p * 3 := by omega
  refine ⟨p * 3 - (k + 3), by omega, ?_⟩
  rw [hd]
  apply ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).mul_dvd_of_dvd_of_dvd
  · apply (factor_test hp h hd).mpr
    rw [show (∑ j ∈ range 3, (3 - 1 : ℕ).choose (2 * j) * j.centralBinom) = 3 by decide]
    simpa using he
  · exact (triple_test hd).mpr ht

-- Parity and the fast recurrence evaluator.

lemma choose_bit (n k : ℕ) :
    (n.choose k : ZMod 2) =
    ((n % 2).choose (k % 2) : ZMod 2) * (n / 2).choose (k / 2) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma catalan_add_choose (k : ℕ) :
    catalan k + (2 * k).choose (k + 1) = k.centralBinom := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  rw [mul_add, succ_mul_catalan_eq_centralBinom,
    mul_comm (k + 1) ((2 * k).choose _), Nat.choose_succ_right_eq,
    show 2 * k - k = k by omega, Nat.centralBinom]
  ring

lemma catalan_parity_even (k : ℕ) :
    (catalan (2 * k) : ZMod 2) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h]
  have he := congrArg (Nat.cast : ℕ → ZMod 2) (succ_mul_catalan_eq_centralBinom (2 * k))
  have hv := (ZMod.natCast_eq_zero_iff _ 2).mpr
    (Nat.two_dvd_centralBinom_of_one_le (show 0 < 2 * k by omega))
  rw [if_neg h]
  simpa [hv, show (2 : ZMod 2) = 0 by decide] using he

lemma catalan_parity_odd (k : ℕ) :
    (catalan (2 * k + 1) : ZMod 2) = catalan k := by
  have h := congrArg (Nat.cast : ℕ → ZMod 2) (catalan_add_choose k)
  have ho := congrArg (Nat.cast : ℕ → ZMod 2) (catalan_add_choose (2 * k + 1))
  rw [Nat.cast_add] at h ho
  rw [(ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.two_dvd_centralBinom_succ (2 * k)),
    choose_bit (2 * (2 * k + 1)) (2 * k + 1 + 1), show 2 * (2 * k + 1) % 2 = 0 by omega,
    show (2 * k + 1 + 1) % 2 = 0 by omega, show 2 * (2 * k + 1) / 2 = 2 * k + 1 by omega,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_succ_succ', Nat.cast_add, ← Nat.centralBinom_eq_two_mul_choose] at ho
  have hz : (2 : ZMod 2) = 0 := by decide
  linear_combination ho - h - (k.centralBinom : ZMod 2) * hz

lemma M_parity_sum (n b : ℕ) (h : n / 2 < b) :
    (M n : ZMod 2) = ∑ k ∈ range b, ((n / 2).choose k : ZMod 2) * catalan k := by
  rw [M_extend n b h, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, choose_bit n (2 * k), show 2 * k % 2 = 0 by omega,
    show 2 * k / 2 = k by omega, Nat.choose_zero_right, Nat.cast_one, one_mul]

lemma sum_pairs (f : ℕ → ZMod 2) (b : ℕ) :
    ∑ k ∈ range (2 * b), f k = ∑ i ∈ range b, (f (2 * i) + f (2 * i + 1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    exact add_assoc _ _ _

lemma M_parity (n : ℕ) :
    (M n : ZMod 2) = 1 + ↑(n / 2 % 2) * M (n / 2) := by
  let b := n / 2 / 2 + 1
  rw [M_parity_sum n (2 * b) (by unfold b; omega), sum_pairs,
    M_parity_sum (n / 2) b (by unfold b; omega), mul_sum]
  have h1 : (1 : ZMod 2) = ∑ i ∈ range b, if i = 0 then (1 : ZMod 2) else 0 := by
    simp [b]
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [choose_bit (n / 2) (2 * k), choose_bit (n / 2) (2 * k + 1),
    show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
    show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, Nat.choose_zero_right,
    Nat.choose_one_right, catalan_parity_even, catalan_parity_odd, Nat.cast_one, one_mul, mul_assoc]
  by_cases hk : k = 0 <;> simp [hk]

lemma M_mod_two_equal (n m : ℕ) (he : n % 4 = 0) (hm : m % 16 = 6) :
    2 ∣ M m + M n := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, M_parity n, M_parity m, M_parity (m / 2),
    M_parity (m / 2 / 2), show n / 2 % 2 = 0 by omega, show m / 2 % 2 = 1 by omega,
    show m / 2 / 2 % 2 = 1 by omega, show m / 2 / 2 / 2 % 2 = 0 by omega]
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
  decide

lemma M_state (n : ℕ) :
    (M n, M (n + 1)) =
    Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
      (fun k a => (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) n := by
  induction n with
  | zero => simp [M_zero, M_one]
  | succ k ih =>
    have h := congrArg (fun a : ℕ × ℕ =>
        (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) ih
    refine Eq.trans ?_ h
    simp only [← M_rec, Nat.mul_div_cancel_left _ (show 0 < k + 4 by omega)]

lemma M_fast (n : ℕ) :
    M n = (Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
      (fun k a => (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) n).1 :=
  congrArg Prod.fst (M_state n)

-- The cases m = 1 and m = 2 near prime multiples.

lemma tri_next {p : ℕ} [Fact p.Prime] (q b : ℕ) (hb : b ≤ 1) :
    (↑(∑ j ∈ range (p * q + b + 1), (p * q + b).choose (2 * j) * j.centralBinom) : ZMod p) =
      ↑(∑ j ∈ range (q + 1), q.choose (2 * j) * j.centralBinom) := by
  have ht : (∑ j ∈ range (b + 1), b.choose (2 * j) * j.centralBinom) = 1 := by
    interval_cases b <;> decide
  have h := tri_lucas (p := p) q b (hb.trans_lt (Fact.out : p.Prime).one_lt)
  rw [tri_coeff, tri_coeff, tri_coeff, ht, Nat.cast_one, one_mul, mul_comm q p, add_comm b] at h
  exact h

lemma last_one {p n q : ℕ} [Fact p.Prime] (hp : 3 < p) (hq : 0 < q) (hn : n + 1 = p * q) :
    (2 : ZMod p) * M n =
      3 * ((if p % 3 = 1 then (1 : ZMod p) else -1) *
        ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom)) +
      ↑(∑ j ∈ range (q + 1), q.choose (2 * j) * j.centralBinom) := by
  have ht := tri_block hq hp
  rw [← hn, Nat.add_sub_cancel] at ht
  have h0 := tri_next (p := p) q 0 (by omega)
  have h1 := tri_next (p := p) q 1 (by omega)
  rw [← hn, add_zero] at h0
  rw [← hn] at h1
  have h := congrArg (Nat.cast : ℕ → ZMod p) (M_adjacent n)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [ht, h0, h1] at h
  linear_combination h

lemma last_two {p n q : ℕ} [Fact p.Prime] (hp : 3 < p) (hq : 0 < q) (hn : n + 2 = p * q) :
    (2 : ZMod p) * M n =
      (if p % 3 = 1 then (1 : ZMod p) else -1) *
        ↑(∑ j ∈ range q, (q - 1).choose (2 * j) * j.centralBinom) -
      ↑(∑ j ∈ range (q + 1), q.choose (2 * j) * j.centralBinom) := by
  have ht := tri_block hq hp
  rw [← hn, show n + 2 - 1 = n + 1 by omega] at ht
  have hl := last_one (n := n + 1) hp hq hn
  have he : (n : ZMod p) + 2 = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p) (n := 2), ← Nat.cast_add, hn, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  have h : (2 : ZMod p) * ↑(∑ j ∈ range (n + 2), (n + 1).choose (2 * j) * j.centralBinom) +
      ((n : ZMod p) + 1) * M n = ((n : ZMod p) + 3) * M (n + 1) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (M_trinomial n)
  rw [ht] at h
  linear_combination -2 * h - hl + 2 * ((M n : ZMod p) - M (n + 1)) * he

lemma one_test {n p : ℕ} (hp : p.Prime) (hlt : 3 < p) (hn : n + 1 = p) :
    1 + n ∣ M 1 + M n ↔ p % 3 = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := last_one (q := 1) (n := n) hlt (by decide) (by simpa using hn)
  rw [show (∑ j ∈ range (1 + 1), (1 : ℕ).choose (2 * j) * j.centralBinom) = 1 by decide] at h
  simp only [sum_range_one, Nat.choose_zero_right, Nat.centralBinom_zero, mul_one, mul_zero,
    Nat.cast_one] at h
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast small_ne (n := 2) (by omega) (by omega : 2 < p)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast small_ne (n := 3) (by omega) hlt
  rw [add_comm 1 n, hn, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, M_one, Nat.cast_one,
    ← mul_right_inj' h2, mul_zero, mul_add, h]
  have hnz : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  split_ifs with he
  · refine iff_of_false (fun ha => mul_ne_zero h2 h3 ?_) (by omega)
    linear_combination ha
  · exact iff_of_true (by ring) (by omega)

lemma unbounded_one (k : ℕ) : ∃ n > k, 1 + n ∣ M 1 + M n := by
  obtain ⟨p, hpk, hp, h⟩ := Nat.forall_exists_prime_gt_and_modEq (k + 3)
    (show 3 ≠ 0 by decide) (show Nat.Coprime 2 3 by decide)
  exact ⟨p - 1, by omega, (one_test hp (by omega) (by omega : p - 1 + 1 = p)).mpr h⟩

lemma two_family {n p : ℕ} (hp : p.Prime) (hlt : 3 < p) (hn : n + 2 = p * 3)
    (h3 : p % 3 = 1) (hd : 2 ∉ Nat.digits 3 p) :
    2 + n ∣ M 2 + M n := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : M 2 = 2 := by rw [M_fast]; decide +kernel
  rw [add_comm 2 n, hn, h2]
  apply ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).mul_dvd_of_dvd_of_dvd
  · have h := last_two hlt (by decide : 0 < 3) hn
    rw [if_pos h3, show (∑ j ∈ range 3, (3 - 1 : ℕ).choose (2 * j) * j.centralBinom) = 3 by decide,
      show (∑ j ∈ range (3 + 1), (3 : ℕ).choose (2 * j) * j.centralBinom) = 7 by decide] at h
    have hne : (2 : ZMod p) ≠ 0 := by exact_mod_cast small_ne (n := 2) (by omega) (by omega : 2 < p)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat, ← mul_right_inj' hne, mul_zero]
    push_cast at h
    linear_combination h
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, M_ternary, show (n + 2) / 3 = p by omega,
      if_neg hd, if_neg (by omega : n % 3 ≠ 2)]
    decide

-- Sufficient tests from the part of a signed integer supported on primes above n.

lemma list_inert {l : List ℕ} (h : l.prod % 3 = 2) : ∃ p ∈ l, p % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons a s ih =>
    rw [List.prod_cons, Nat.mul_mod] at h
    rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h0 | h1 | h2
    · simp [h0] at h
    · rw [h1, one_mul, Nat.mod_mod] at h
      obtain ⟨p, hp, he⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, he⟩
    · exact ⟨a, by simp, h2⟩

lemma rough_inert {x : ℤ} {n : ℕ}
    (h : (x.natAbs.primeFactorsList.filter (fun p => n < p)).prod % 3 = 2) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ p % 3 = 2 ∧ (p : ℤ) ∣ x := by
  obtain ⟨p, hp, he⟩ := list_inert h
  obtain ⟨hf, hlt⟩ := List.mem_filter.mp hp
  exact ⟨p, of_decide_eq_true hlt, Nat.prime_of_mem_primeFactorsList hf, he,
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactorsList hf)⟩

lemma rough_prime {k : ℕ}
    (h : (((-3 : ℤ) ^ (k + 1) * M (k + 3) - M k).natAbs.primeFactorsList.filter
      (fun p => k + 3 < p)).prod % 3 = 2) :
    ∃ m : ℕ, 0 < m ∧ m + (k + 3) ∣ M m + M (k + 3) := by
  obtain ⟨p, hlt, hp, he, hd⟩ := rough_inert h
  exact prime_case hp hlt (by simpa [he, sub_eq_add_neg] using hd)

lemma rough_triple {k : ℕ}
    (h : (((-3 : ℤ) ^ (k + 1) * M (k + 3) - 3 * M k).natAbs.primeFactorsList.filter
      (fun p => k + 3 < p)).prod % 3 = 2)
    (h0 : (k + 3) % 9 < 3) (ht : 2 ∈ Nat.digits 3 ((k + 5) / 3)) :
    ∃ m : ℕ, 0 < m ∧ m + (k + 3) ∣ M m + M (k + 3) := by
  obtain ⟨p, hlt, hp, he, hd⟩ := rough_inert h
  apply triple_case hp hlt
  · simpa [he, sub_eq_add_neg] using hd
  · have hm : 2 ∈ Nat.digits 3 (p - (k + 3) / 3) := by
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) (by omega : p - (k + 3) / 3 ≠ 0)]
      exact List.mem_cons.mpr (Or.inl (by omega))
    exact ⟨iff_of_true ht hm, fun _ => ht⟩

-- Digit products and the squarefree divisibility criterion.

lemma tri_fast (n : ℕ) :
    (∑ j ∈ range (n + 1), n.choose (2 * j) * j.centralBinom) =
      ((n + 2) * M n - n * M (n - 1)) / 2 := by
  cases n with
  | zero => simp [M_zero]
  | succ k =>
    change (∑ j ∈ range (k + 2), (k + 1).choose (2 * j) * j.centralBinom) =
      ((k + 3) * M (k + 1) - (k + 1) * M k) / 2
    rw [← M_trinomial k, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma tri_digits {p : ℕ} [Fact p.Prime] (t : ℕ → ℕ)
    (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom) (n : ℕ) :
    (t n : ZMod p) = ↑((Nat.digits p n).map t).prod := by
  have hp := (Fact.out : p.Prime).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, ht]
    have hh := tri_lucas (p := p) (n / p) (n % p) (Nat.mod_lt _ (by omega))
    rw [show n % p + n / p * p = n by rw [mul_comm, Nat.mod_add_div],
      tri_coeff, tri_coeff, tri_coeff, ← ht, ← ht, ← ht] at hh
    rw [Nat.digits_eq_cons_digits_div hp hn, List.map_cons, List.prod_cons, Nat.cast_mul,
      ← ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp), hh]

lemma odd_digit_test {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (t : ℕ → ℕ)
    (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom)
    (n m : ℕ) :
    p ∣ M m + M n ↔
    3 * ((Nat.digits p m).map t).prod + 2 * ((Nat.digits p (m + 1)).map t).prod +
        2 * M n ≡ ((Nat.digits p (m + 2)).map t).prod [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast small_ne (n := 2) (by decide) (by have := hp.two_le; omega : 2 < p)
  have h : (2 : ZMod p) * M m + t (m + 2) = 3 * t m + 2 * t (m + 1) := by
    rw [ht, ht, ht]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (M_adjacent m)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [← tri_digits t ht, ← tri_digits t ht, ← tri_digits t ht, ← h, ← mul_right_inj' h2,
    mul_zero, mul_add]
  constructor
  · intro h0
    linear_combination h0
  · intro h0
    linear_combination h0

lemma coprime_list_prod {p : ℕ} {s : List ℕ} (hc : ∀ q ∈ s, p.Coprime q) :
    p.Coprime s.prod := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.prod_cons]
    exact (hc _ (by simp)).mul_right (ih fun y hy => hc y (by simp [hy]))

lemma list_dvd {s : List ℕ} {x : ℕ} (hc : s.Pairwise Nat.Coprime)
    (hd : ∀ p ∈ s, p ∣ x) : s.prod ∣ x := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (coprime_list_prod hc.1).mul_dvd_of_dvd_of_dvd (hd a (by simp))
      (ih hc.2 fun p hp => hd p (by simp [hp]))

lemma parity_valuation (n : ℕ) :
    (M n : ZMod 2) = 1 + ↑(padicValNat 2 (n / 2 + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [M_parity]
    by_cases hb : n / 2 % 2 = 0
    · rw [hb, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n / 2 + 1)]
      simp
    · rw [show n / 2 % 2 = 1 by omega, Nat.cast_one, one_mul, ih (n / 2) (by omega),
        show n / 2 + 1 = 2 * (n / 2 / 2 + 1) by omega,
        padicValNat.mul (by decide : 2 ≠ 0) (by omega),
        padicValNat.self (by decide : 1 < 2), Nat.cast_add, Nat.cast_one]

lemma even_digit_test (n m : ℕ) :
    2 ∣ M m + M n ↔
      padicValNat 2 (m / 2 + 1) ≡ padicValNat 2 (n / 2 + 1) [MOD 2] := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, parity_valuation, parity_valuation,
    ← ZMod.natCast_eq_natCast_iff]
  generalize (↑(padicValNat 2 (m / 2 + 1)) : ZMod 2) = a
  generalize (↑(padicValNat 2 (n / 2 + 1)) : ZMod 2) = b
  revert a b
  decide

lemma local_test {r : ℕ} (hr : r.Prime) (t : ℕ → ℕ)
    (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom)
    (n m : ℕ) :
    r ∣ M m + M n ↔
      if r = 2 then padicValNat 2 (m / 2 + 1) ≡ padicValNat 2 (n / 2 + 1) [MOD 2]
      else
        let d := fun j => ((Nat.digits r j).map t).prod
        3 * d m + 2 * d (m + 1) + 2 * M n ≡ d (m + 2) [MOD r] := by
  split_ifs with he
  · subst r
    exact even_digit_test n m
  · exact odd_digit_test hr he t ht n m

lemma squarefree_test {p q k m : ℕ} (hp : p.Prime) (hl : k + 3 < p)
    (he : m + (k + 3) = p * q) (hs : Squarefree q) (hc : p.Coprime q)
    (t : ℕ → ℕ) (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom) :
    p * q ∣ M m + M (k + 3) ↔
      (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
        (if p % 3 = 1 then (1 : ℤ) else -1) * t (q - 1) * M k ∧
      ∀ r ∈ q.primeFactors,
        if r = 2 then padicValNat 2 (m / 2 + 1) ≡ padicValNat 2 ((k + 3) / 2 + 1) [MOD 2]
        else
          let d := fun j => ((Nat.digits r j).map t).prod
          3 * d m + 2 * d (m + 1) + 2 * M (k + 3) ≡ d (m + 2) [MOD r] := by
  have hq : 0 < q := Nat.pos_of_ne_zero hs.ne_zero
  have hf := factor_test hp hl he
  rw [← Nat.sub_add_cancel hq] at hf
  rw [show q - 1 + 1 - 1 = q - 1 by omega, ← ht] at hf
  rw [← hf]
  constructor
  · intro h
    refine ⟨(dvd_mul_right ..).trans h, fun r hr => ?_⟩
    obtain ⟨hrp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    exact (local_test hrp t ht _ _).mp (hd.trans ((dvd_mul_left ..).trans h))
  · rintro ⟨h, hq'⟩
    apply hc.mul_dvd_of_dvd_of_dvd h
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    refine Finset.prod_primes_dvd _ (fun r hr => (Nat.mem_primeFactors.mp hr).1.prime) ?_
    intro r hr
    exact (local_test (Nat.mem_primeFactors.mp hr).1 t ht _ _).mpr (hq' r hr)

/-- The prime factor tests recover divisibility by an arbitrary squarefree modulus. -/
lemma squarefree_digits {d : ℕ} (hd : Squarefree d) (t : ℕ → ℕ)
    (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom)
    (n m : ℕ) :
    d ∣ M m + M n ↔ ∀ r ∈ d.primeFactors,
      if r = 2 then padicValNat 2 (m / 2 + 1) ≡ padicValNat 2 (n / 2 + 1) [MOD 2]
      else
        let u := fun j => ((Nat.digits r j).map t).prod
        3 * u m + 2 * u (m + 1) + 2 * M n ≡ u (m + 2) [MOD r] := by
  constructor
  · intro h r hr
    obtain ⟨hrp, hr', _⟩ := Nat.mem_primeFactors.mp hr
    exact (local_test hrp t ht n m).mp (hr'.trans h)
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    refine Finset.prod_primes_dvd _ (fun r hr => (Nat.mem_primeFactors.mp hr).1.prime) ?_
    intro r hr
    exact (local_test (Nat.mem_primeFactors.mp hr).1 t ht n m).mpr (h r hr)

-- Certificate verification by recurrence, bounded trial division and digit products.

lemma small_table (lo hi : ℕ) (ws holes : List ℕ) (hl : hi ≤ lo + ws.length)
    (check :
      let v := fun n => (Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
        (fun k a => (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) n).1
      (ws.zipIdx lo).all (fun x => decide ((0 < x.1 ∧ x.1 + x.2 ∣ v x.1 + v x.2) ∨
          x.2 ∈ holes)) = true) :
    ∀ n, lo ≤ n → n < hi → (∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n) ∨ n ∈ holes := by
  intro n hn hu
  dsimp only at check
  simp only [List.all_eq_true, decide_eq_true_eq, List.forall_mem_zipIdx] at check
  have h := check (n - lo) (by omega)
  simp only [Nat.add_sub_of_le hn] at h
  rcases h with ⟨hm, hd⟩ | h
  · exact Or.inl ⟨_, hm, by rw [M_fast, M_fast n]; exact hd⟩
  · exact Or.inr h

lemma trial_prime {p b : ℕ} (h : 2 ≤ p ∧ p < b ^ 2 ∧
    (List.range b).all (fun d => decide (d < 2 ∨ ¬ d ∣ p)) = true) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hle => ?_⟩
  have hlt : m < b := lt_of_le_of_lt hle (Nat.sqrt_lt.mpr (by simpa [sq] using h.2.1))
  have hh := List.all_eq_true.mp h.2.2 _ (List.mem_range.mpr hlt)
  exact (of_decide_eq_true hh).resolve_left (not_lt.mpr hm)

lemma bounded_digits (r : ℕ) (hr : 1 < r) (t : ℕ → ℕ) (ht : t 0 = 1)
    (b j : ℕ) (hj : j < r ^ b) :
    ((Nat.digits r j).map t).prod =
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ f a => t (a % r) * f (a / r)) b j := by
  induction b generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp [show j = 0 by omega]
  | succ b ih =>
    have h' : j / r < r ^ b := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr
      (by rwa [pow_succ] at hj)
    change _ = t (j % r) * Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ f a => t (a % r) * f (a / r)) b (j / r)
    rw [← ih _ h']
    by_cases h : j = 0
    · simp [h, ht]
    · rw [Nat.digits_eq_cons_digits_div hr h, List.map_cons, List.prod_cons]

lemma cofactor_certificate (n p : ℕ) (s : List ℕ) (v t : ℕ → ℕ)
    (hv : ∀ a, M a = v a)
    (ht : ∀ a, t a = ∑ j ∈ range (a + 1), a.choose (2 * j) * j.centralBinom)
    (hn : 3 ≤ n) (hp : p.Prime) (hlt : n < p) (hs : 0 < s.prod)
    (hc : p.Coprime s.prod) (hw : s.Pairwise Nat.Coprime)
    (he : (p : ℤ) ∣ (-3 : ℤ) ^ (n - 2) * v n +
      (if p % 3 = 1 then (1 : ℤ) else -1) * t (s.prod - 1) * v (n - 3))
    (hd : ∀ r ∈ s, r.Prime ∧
      (if r = 2 then n % 4 = 0 ∧ (p * s.prod - n) % 16 = 6 else
        let d := fun j => ((Nat.digits r j).map t).prod
        3 * d (p * s.prod - n) + 2 * d (p * s.prod - n + 1) + 2 * v n ≡
          d (p * s.prod - n + 2) [MOD r])) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  have hlt' := hlt.trans_le (Nat.le_mul_of_pos_right p hs)
  have eq := Nat.sub_add_cancel hlt'.le
  refine ⟨p * s.prod - n, by omega, ?_⟩
  rw [eq]
  apply hc.mul_dvd_of_dvd_of_dvd
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    apply (factor_test hp hlt eq).mpr
    rw [← hv, ← hv, ht, Nat.sub_add_cancel hs] at he
    simpa using he
  · apply list_dvd hw
    intro r hr
    obtain ⟨hrp, hh⟩ := hd r hr
    split_ifs at hh with h
    · subst r
      exact M_mod_two_equal _ _ hh.1 hh.2
    · apply (odd_digit_test hrp h t ht _ _).mpr
      rw [hv n]
      exact hh

lemma cofactor_table (rows : List (ℕ × ℕ × ℕ × List ℕ))
    (check :
      let v := fun n => (Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
        (fun k a => (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) n).1
      let t := fun a => ((a + 2) * v a - a * v (a - 1)) / 2
      rows.all (fun row =>
        let n := row.1
        let p := row.2.1
        let b := row.2.2.1
        let s := row.2.2.2
        let m := p * s.prod - n
        decide (3 ≤ n ∧ (2 ≤ p ∧ p < b ^ 2 ∧
          (List.range b).all (fun d => decide (d < 2 ∨ ¬ d ∣ p)) = true) ∧ n < p ∧ 0 < s.prod ∧ p.Coprime s.prod ∧
          s.Pairwise Nat.Coprime ∧
          (p : ℤ) ∣ (-3 : ℤ) ^ (n - 2) * v n +
            (if p % 3 = 1 then (1 : ℤ) else -1) * t (s.prod - 1) * v (n - 3) ∧
          ∀ r ∈ s, (2 ≤ r ∧ r < (min r 38) ^ 2 ∧ (List.range (min r 38)).all
            (fun d => decide (d < 2 ∨ ¬ d ∣ r)) = true) ∧
            (if r = 2 then n % 4 = 0 ∧ m % 16 = 6 else
              m + 2 < r ^ 22 ∧
              let d := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
                (fun _ f a => t (a % r) * f (a / r)) 22
              3 * d m + 2 * d (m + 1) + 2 * v n ≡ d (m + 2) [MOD r]))) = true) :
    ∀ n ∈ rows.map Prod.fst, ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  intro n hn
  obtain ⟨⟨n, p, b, s⟩, hrow, rfl⟩ := List.mem_map.mp hn
  dsimp only at check
  have h := List.all_eq_true.mp check _ hrow
  dsimp only at h
  rw [decide_eq_true_eq] at h
  obtain ⟨h0, hp, hlt, hs, hc, hw, he, hd⟩ := h
  let v := fun n => (Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun k a => (a.2, ((2 * k + 5) * a.2 + 3 * (k + 1) * a.1) / (k + 4))) n).1
  let t := fun a => ((a + 2) * v a - a * v (a - 1)) / 2
  have ht0 : t 0 = 1 := by unfold t v; decide +kernel
  refine cofactor_certificate n p s v t M_fast ?_ h0 (trial_prime hp) hlt hs hc hw he ?_
  · intro a
    rw [tri_fast, M_fast, M_fast (a - 1)]
  · intro r hr
    obtain ⟨hrr, hh⟩ := hd r hr
    have hrp := trial_prime hrr
    refine ⟨hrp, ?_⟩
    split_ifs at hh ⊢ with hr2
    · exact hh
    · obtain ⟨hb, hh⟩ := hh
      dsimp only
      rw [bounded_digits r hrp.one_lt t ht0 22 _ (by omega),
          bounded_digits r hrp.one_lt t ht0 22 _ (by omega),
          bounded_digits r hrp.one_lt t ht0 22 _ hb]
      exact hh

-- Large witnesses are given by a prime, a trial division bound and a list of cofactor primes.

lemma combine_examples {l r : List ℕ}
    (hl : ∀ n ∈ l, ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n)
    (hr : ∀ n ∈ r, ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n) :
    ∀ n ∈ l ++ r, ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  intro n hn
  exact (List.mem_append.mp hn).elim (hl n) (hr n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_1 : ∀ n ∈
    [11, 111, 251, 288, 306, 323, 326, 331, 332, 477, 659, 747],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(11, 1583, 40, [43]), (111, 11933, 110, [157]), (251, 15107, 123, [31]),
     (288, 37879, 195, [3]), (306, 547, 24, [47]), (323, 1889, 44, [151]), (326, 46447, 216, []),
     (331, 2999, 55, [13]), (332, 782473, 885, [2, 5, 13]), (477, 12641, 113, [3]),
     (659, 2411, 50, [3]), (747, 9547, 98, [3, 83])]
    (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_2 : ∀ n ∈
    [750, 763, 815, 817, 819, 831, 846, 898, 925, 937, 998],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(750, 2140121, 1463, []), (763, 2707, 53, [47]), (815, 158359, 398, [3]),
     (817, 1151, 34, [19]), (819, 1949, 45, [97]), (831, 20533, 144, []), (846, 48673, 221, []),
     (898, 25919, 161, []), (925, 168491, 411, [3]), (937, 182471, 428, [3]),
     (998, 1400131, 1184, [97])]
    (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_3 : ∀ n ∈
    [1001, 1006, 1010, 1051, 1053, 1087, 1278, 1322, 1338, 1401, 1414],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(1001, 13441, 116, [79]), (1006, 11821, 109, [1319]), (1010, 3623, 61, [5, 11]),
     (1051, 1451, 39, [83]), (1053, 25447, 160, []), (1087, 47581, 219, []),
     (1278, 8539, 93, [7, 17]), (1322, 33893, 185, []), (1338, 129841, 361, []),
     (1401, 1823, 43, [5]), (1414, 1663, 41, [3, 5])]
    (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_4 : ∀ n ∈
    [1416, 1423, 1506, 1547, 1566, 1713, 1731, 1771],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(1416, 6043, 78, [3, 499]), (1423, 3121, 56, [3]), (1506, 8521, 93, []),
     (1547, 6373, 80, [3]), (1566, 22483, 150, [281]), (1713, 335693, 580, [17, 23]),
     (1731, 1801, 43, [3, 17]), (1771, 82193, 287, [3, 5, 317])]
    (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_5 : ∀ n ∈
    [1782, 1790, 1816, 1817, 1855, 1934, 1947, 1953, 1980, 1987],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(1782, 18749, 137, []), (1790, 10159, 101, [3, 5]), (1816, 5849, 77, [3, 5]),
     (1817, 472103, 688, [3, 23]), (1855, 12071, 110, [89]), (1934, 20483, 144, [199]),
     (1947, 44417, 211, [3]), (1953, 95287, 309, [3]), (1980, 2447, 50, [3, 13]),
     (1987, 6037, 78, [3])]
    (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma examples_6 : ∀ n ∈
    [1998, 2018, 2043, 2061, 2067, 2095, 2126, 2170, 2187],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact cofactor_table
    [(1998, 14683, 122, [3]), (2018, 4021, 64, [3]), (2043, 7949, 90, [3, 11, 13]),
     (2061, 37447, 194, [3]), (2067, 16301, 128, [3, 5]), (2095, 29021, 171, [3]),
     (2126, 3853, 63, [3]), (2170, 50459, 225, [3, 467]), (2187, 268519, 519, [])]
    (by decide +kernel)

lemma cofactor_examples : ∀ n ∈
    [11, 111, 251, 288, 306, 323, 326, 331, 332, 477, 659, 747, 750, 763, 815, 817, 819, 831, 846,
      898, 925, 937, 998, 1001, 1006, 1010, 1051, 1053, 1087, 1278, 1322, 1338, 1401, 1414, 1416,
      1423, 1506, 1547, 1566, 1713, 1731, 1771, 1782, 1790, 1816, 1817, 1855, 1934, 1947, 1953,
      1980, 1987, 1998, 2018, 2043, 2061, 2067, 2095, 2126, 2170, 2187],
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  exact combine_examples examples_1 (combine_examples examples_2 (combine_examples examples_3
    (combine_examples examples_4 (combine_examples examples_5 examples_6))))

-- Small witnesses follow the table at https://oeis.org/A248137/b248137.txt.
-- A zero marks a case covered by cofactor_examples. Lean checks every divisibility.

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma small_examples : ∀ n : ℕ, 1 ≤ n → n < 2188 → (∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n) ∨
    n ∈ [11, 111, 251, 288, 306, 323, 326, 331, 332, 477, 659, 747, 750, 763, 815, 817, 819, 831,
      846, 898, 925, 937, 998, 1001, 1006, 1010, 1051, 1053, 1087, 1278, 1322, 1338, 1401, 1414,
      1416, 1423, 1506, 1547, 1566, 1713, 1731, 1771, 1782, 1790, 1816, 1817, 1855, 1934, 1947,
      1953, 1980, 1987, 1998, 2018, 2043, 2061, 2067, 2095, 2126, 2170, 2187] := by
  refine small_table 1 2188
    [1, 1, 244, 1, 23, 4, 1, 1, 3494, 1, 0, 4, 20, 18, 35, 1, 4, 14, 32, 13, 21, 1, 5, 22, 172, 7,
     8, 1, 1, 28, 14, 19, 2, 178, 15, 227, 2, 6, 109, 1, 22, 122, 47, 22, 126, 1, 43, 60, 41, 18,
     24, 1, 13, 23, 21, 24, 126, 1, 152, 6, 53, 18, 474, 161, 13, 782, 290, 24, 80, 1, 181, 49, 31,
     133, 16, 68, 22, 2, 334, 12, 364, 1, 206, 248, 101, 21, 8, 1, 82, 190, 2, 72, 52, 76, 101, 6,
     14, 18, 88, 1, 85, 100, 14, 55, 125, 1, 131, 44, 2, 10, 0, 1, 631, 338, 15, 3593, 16, 387, 560,
     476, 169, 42, 50, 86, 105, 15, 42, 19, 37, 1, 16, 285, 32, 20, 69, 1, 145, 303, 131, 73, 389,
     321, 46, 87, 44, 1042, 18, 1, 103, 6, 296, 59, 133, 75, 500, 44, 82, 19, 69, 200, 64, 15, 554,
     85, 73, 1, 22, 48, 65, 103, 123, 1, 97, 218, 344, 148, 390, 1, 864, 72, 5, 70, 469, 49, 193,
     42, 219, 126, 977, 1, 2710, 486, 21, 729, 131, 1, 6, 40, 184, 52, 72, 122, 148, 48, 216, 15,
     456, 283, 350, 1081, 344, 72, 135, 16, 8, 126, 44, 174, 187, 158, 76, 51, 296, 27, 24, 1, 36,
     40, 55, 99, 17, 1, 76, 95, 56, 448, 365, 1, 108, 137, 190, 1317, 190, 3, 28, 1352, 282, 84,
     1858, 1, 0, 28, 4197, 1422, 80, 1, 58, 770, 298, 43, 21, 1, 285, 262, 524, 41, 78, 1, 476, 82,
     340, 811, 1735, 23, 460, 85, 46, 224, 829, 1, 780, 247, 188, 184, 126, 416, 40, 0, 221, 67,
     131, 1, 610, 32, 584, 151, 314, 46, 227, 124, 133, 298, 74, 184, 410, 0, 1103, 102, 919, 1, 5,
     87, 401, 46, 1638, 1, 173, 2, 122, 77, 95, 1005, 0, 2456, 2, 0, 5, 24, 39, 2651, 0, 0, 692, 79,
     68, 1105, 2369, 98, 32, 271, 421, 80, 53, 175, 775, 1, 142, 147, 4725, 209, 781, 1, 2247, 143,
     203, 181, 55, 1, 2850, 358, 2, 250, 59, 81, 41, 471, 74, 252, 25, 187, 579, 672, 149, 103, 33,
     697, 1612, 369, 227, 99, 369, 1, 76, 373, 36, 370, 118, 1, 41, 150, 104, 199, 909, 1390, 424,
     100, 464, 431, 447, 1, 313, 139, 494, 160, 220, 101, 385, 352, 7, 138, 555, 1432, 316, 167, 5,
     286, 24, 1, 715, 1177, 341, 2173, 538, 395, 178, 1085, 203, 248, 669, 1, 154, 1292, 860, 2479,
     195, 212, 76, 8, 17, 166, 33, 1, 43, 48, 22, 229, 50, 1, 346, 633, 114, 211, 381, 416, 586, 53,
     385, 154, 2160, 1, 49, 915, 50, 235, 297, 1, 1539, 1692, 20, 73, 167, 617, 247, 63, 27, 120, 0,
     1, 73, 15, 212, 98, 162, 23, 161, 51, 165, 181, 445, 1, 52, 158, 158, 403, 22, 473, 607, 151,
     211, 24, 137, 1, 862, 168, 233, 298, 99, 1, 177, 508, 569, 259, 5, 1058, 507, 54, 20, 127,
     3231, 1, 1105, 465, 228, 265, 1567, 41, 43, 1617, 506, 39, 190, 12, 385, 24, 368, 73, 561, 423,
     124, 705, 1351, 71, 231, 440, 214, 129, 827, 112, 237, 308, 1321, 240, 68, 163, 63, 1, 181,
     1242, 1067, 22, 181, 1, 1624, 5, 17, 854, 87, 1, 196, 935, 203, 139, 41, 481, 1395, 643, 173,
     147, 371, 13, 886, 48, 149, 52, 369, 1, 2236, 28, 234, 2110, 144, 1, 234, 1091, 1184, 511, 437,
     1, 328, 390, 198, 31, 294, 128, 321, 580, 497, 481, 48, 293, 86, 28, 71, 68, 167, 1, 472, 75,
     155, 313, 241, 77, 243, 51, 128, 175, 1240, 12, 121, 28, 113, 124, 69, 473, 198, 343, 94, 388,
     156, 1, 313, 402, 47, 103, 321, 1, 550, 126, 277, 247, 316, 1, 1119, 450, 1304, 316, 657, 1, 0,
     550, 1018, 223, 869, 1188, 61, 26, 227, 262, 297, 212, 3664, 348, 137, 235, 195, 1, 596, 347,
     176, 228, 624, 1, 943, 299, 1364, 2986, 994, 59, 990, 585, 3467, 8, 167, 572, 154, 2136, 197,
     234, 283, 1, 1321, 5049, 780, 355, 55, 4178, 1099, 237, 1335, 20, 612, 380, 1045, 177, 155,
     4720, 77, 1, 1794, 73, 392, 3123, 123, 132, 84, 126, 1317, 197, 194, 2089, 4242, 4555, 927,
     1108, 481, 1452, 109, 569, 3222, 1940, 2048, 1, 110, 699, 305, 238, 0, 2948, 999, 0, 2006, 144,
     807, 1486, 614, 115, 839, 555, 5350, 1, 3033, 602, 0, 2545, 31, 2497, 1914, 73, 98, 130, 235,
     1, 16, 104, 345, 40, 1658, 221, 194, 281, 68, 66, 651, 153, 1228, 1281, 428, 96, 285, 16, 97,
     416, 932, 959, 134, 1, 237, 177, 1253, 70, 2097, 371, 451, 96, 96, 36, 637, 1, 122, 2426, 2,
     1668, 170, 277, 0, 639, 0, 1890, 0, 1, 342, 820, 586, 76, 180, 1, 120, 21, 279, 3378, 0, 2257,
     154, 335, 67, 614, 497, 1, 37, 382, 1665, 201, 76, 73, 167, 0, 2, 3160, 407, 1163, 220, 54,
     365, 214, 153, 1, 151, 1770, 99, 103, 2249, 1, 1769, 92, 32, 367, 876, 157, 629, 339, 956, 73,
     56, 190, 70, 867, 176, 1930, 435, 1, 282, 1170, 962, 445, 157, 1, 49, 886, 167, 19, 10, 485,
     725, 665, 1049, 451, 82, 0, 262, 375, 376, 875, 927, 208, 201, 42, 2744, 397, 57, 1, 1608, 22,
     1820, 130, 303, 608, 248, 408, 309, 160, 172, 186, 22, 390, 0, 133, 733, 1, 2039, 1035, 1355,
     166, 5202, 52, 570, 126, 0, 1066, 922, 1, 64, 147, 139, 73, 60, 1, 1843, 37, 293, 445, 1329, 1,
     261, 159, 164, 481, 78, 87, 238, 512, 53, 883, 6, 25, 53, 860, 1044, 148, 561, 1, 88, 196, 269,
     963, 364, 1, 189, 2, 523, 2197, 1406, 1, 617, 982, 133, 243, 978, 365, 206, 87, 333, 1252, 129,
     95, 616, 1620, 276, 0, 65, 13, 0, 517, 470, 179, 269, 0, 1302, 404, 2, 0, 499, 1, 130, 667, 64,
     424, 1362, 1, 147, 397, 365, 139, 2426, 140, 338, 971, 806, 44, 605, 1, 1228, 804, 1481, 237,
     930, 101, 3961, 530, 166, 523, 3574, 146, 1252, 180, 380, 136, 157, 1, 223, 45, 0, 1286, 0,
     156, 4272, 1664, 589, 41, 5299, 1, 593, 1060, 498, 428, 469, 74, 559, 1247, 3642, 190, 132,
     680, 895, 1287, 155, 360, 364, 1014, 2117, 166, 210, 1646, 4142, 167, 426, 962, 0, 2816, 526,
     1, 594, 2555, 782, 301, 711, 1, 823, 71, 608, 267, 312, 1, 307, 177, 336, 737, 15, 1, 1015,
     150, 96, 559, 501, 174, 2602, 1125, 1730, 72, 210, 928, 100, 114, 186, 565, 156, 293, 397, 896,
     1076, 311, 3720, 109, 5, 3057, 880, 103, 2679, 725, 856, 223, 189, 235, 7, 368, 866, 366, 1310,
     384, 678, 1, 1873, 1150, 557, 533, 684, 252, 544, 232, 905, 292, 180, 1, 610, 91, 446, 130,
     1683, 155, 226, 882, 139, 145, 13, 230, 55, 3572, 420, 122, 842, 1, 1255, 286, 864, 595, 1191,
     1, 2131, 201, 71, 868, 1185, 1, 2047, 138, 224, 97, 234, 73, 202, 444, 2417, 402, 296, 1316,
     313, 69, 2768, 193, 1213, 190, 220, 390, 1209, 234, 450, 1, 862, 21, 188, 49, 74, 1, 454, 328,
     833, 669, 431, 1, 1183, 1443, 374, 189, 1413, 73, 232, 3507, 752, 445, 510, 627, 341, 558, 868,
     3958, 1545, 68, 149, 173, 1124, 178, 271, 71, 628, 443, 1181, 113, 173, 1, 2563, 312, 117,
     1195, 2443, 198, 921, 129, 236, 520, 173, 536, 1522, 60, 343, 999, 219, 1, 1789, 0, 611, 205,
     24, 1, 346, 180, 128, 301, 287, 1, 1281, 170, 542, 292, 156, 3683, 168, 1663, 180, 1507, 18, 1,
     733, 534, 167, 598, 150, 1, 643, 416, 854, 472, 214, 1008, 3601, 527, 2906, 71, 242, 1, 301,
     285, 4, 0, 3059, 134, 103, 275, 698, 166, 26, 1143, 1002, 2692, 183, 24, 441, 188, 60, 0, 2555,
     760, 4992, 611, 1540, 1302, 542, 211, 787, 1204, 988, 1557, 94, 246, 429, 74, 666, 156, 479,
     2665, 75, 1, 503, 1017, 1158, 685, 534, 1, 166, 59, 1421, 895, 1679, 1, 409, 963, 554, 15, 215,
     47, 1174, 294, 814, 55, 97, 134, 625, 1439, 348, 316, 177, 394, 2622, 1200, 1962, 1155, 575,
     908, 1126, 428, 137, 487, 0, 957, 1507, 564, 497, 64, 2049, 1, 1128, 237, 939, 364, 1233, 0,
     850, 0, 96, 958, 636, 704, 712, 137, 0, 448, 85, 1, 4326, 2420, 391, 292, 183, 1, 864, 1507,
     1172, 365, 2301, 1, 613, 92, 125, 718, 1230, 1460, 508, 1293, 542, 364, 711, 1, 562, 189, 374,
     42, 64, 120, 100, 2706, 190, 375, 1701, 77, 976, 804, 221, 430, 2130, 169, 765, 46, 104, 492,
     633, 2402, 219, 588, 85, 664, 258, 1, 1033, 3485, 72, 745, 46, 1, 196, 263, 77, 669, 3123, 1,
     577, 123, 24, 71, 57, 1, 58, 1319, 266, 16, 17, 2171, 281, 0, 720, 436, 378, 1, 1210, 201, 374,
     313, 348, 392, 157, 714, 1660, 676, 897, 1, 1696, 168, 293, 510, 534, 489, 1593, 85, 156, 480,
     501, 84, 220, 1558, 1693, 169, 467, 1343, 167, 48, 573, 775, 177, 1454, 0, 1357, 1681, 514,
     1179, 1, 73, 1353, 406, 348, 681, 1, 2933, 1558, 453, 517, 1524, 536, 33, 0, 149, 1662, 217, 1,
     4243, 48, 263, 664, 157, 1692, 580, 190, 396, 70, 390, 1, 94, 635, 157, 718, 1643, 1011, 805,
     390, 1516, 80, 1188, 95, 1635, 295, 593, 139, 783, 1, 712, 450, 3200, 151, 726, 1, 8, 127, 257,
     481, 51, 1, 1276, 274, 14, 128, 528, 1, 2875, 996, 261, 184, 1614, 276, 159, 426, 2111, 3353,
     1205, 374, 2805, 2827, 31, 1255, 1595, 1, 196, 315, 1, 220, 25, 383, 1363, 480, 956, 1082,
     2083, 953, 881, 1007, 212, 715, 901, 230, 670, 948, 2093, 190, 198, 176, 301, 1568, 1296, 160,
     86, 1, 299, 812, 644, 1560, 156, 1456, 181, 285, 658, 841, 45, 14, 328, 1596, 701, 2830, 882,
     143, 1545, 1095, 1526, 384, 5, 1153, 3307, 369, 153, 448, 1569, 1, 453, 385, 3392, 64, 1461,
     481, 4487, 432, 1508, 570, 75, 1, 5397, 1653, 575, 301, 0, 1481, 1291, 240, 342, 1281, 145, 1,
     153, 634, 1284, 134, 690, 170, 194, 6, 301, 574, 0, 1, 545, 1363, 273, 57, 1042, 2179, 2251,
     198, 2078, 994, 1563, 1424, 598, 437, 2555, 76, 1822, 95, 436, 1801, 3773, 1198, 675, 533, 465,
     439, 37, 237, 3543, 995, 2164, 341, 3517, 207, 266, 68, 215, 858, 0, 127, 141, 449, 1276, 171,
     446, 370, 99, 3160, 256, 0, 1751, 1192, 223, 1, 307, 2715, 1277, 0, 1295, 171, 509, 669, 347,
     600, 714, 1228, 286, 1544, 918, 269, 942, 209, 4945, 29, 4040, 607, 57, 1, 906, 982, 3620, 4,
     1433, 0, 0, 1262, 1700, 181, 20, 1, 229, 499, 1913, 274, 4059, 1844, 649, 125, 221, 135, 465,
     689, 1903, 348, 186, 1141, 146, 932, 281, 615, 947, 469, 855, 1, 1129, 824, 53, 394, 318, 885,
     1502, 221, 0, 931, 384, 249, 3379, 950, 782, 532, 504, 65, 525, 2814, 468, 1129, 2796, 1, 140,
     364, 393, 1906, 1140, 1, 1057, 1848, 482, 943, 4237, 1469, 154, 157, 77, 711, 871, 1, 454, 141,
     510, 502, 96, 1103, 177, 855, 209, 3869, 174, 1, 1249, 42, 1562, 342, 277, 1, 712, 1143, 407,
     379, 567, 1, 695, 767, 47, 673, 2696, 230, 1089, 1191, 1373, 642, 603, 1883, 77, 1633, 444,
     489, 1590, 1, 4288, 70, 776, 0, 666, 710, 895, 2289, 1868, 409, 375, 2367, 4854, 151, 1970,
     1258, 0, 1, 199, 156, 469, 316, 0, 573, 214, 997, 533, 1174, 2769, 16, 2677, 1393, 5083, 985,
     1569, 410, 76, 231, 4685, 78, 1152, 1, 214, 1972, 21, 292, 695, 1, 1144, 0, 230, 3079, 755,
     342, 85, 1314, 0, 249, 639, 867, 1161, 375, 226, 110, 1524, 1, 672, 0, 464, 379, 150, 1, 427,
     966, 1337, 751, 225, 862, 289, 1257, 2795, 544, 13, 172, 53, 540, 509, 0, 75, 452, 1285, 1206,
     1721, 1015, 5004, 1, 5064, 1950, 594, 805, 394, 593, 151, 645, 1707, 439, 159, 1, 409, 2038,
     938, 1642, 0, 896, 569, 96, 101, 684, 714, 3341, 1324, 33, 125, 40, 2841, 157, 1318, 1033,
     3050, 328, 0, 1, 3643, 495, 158, 2062, 0, 1, 1684, 1545, 1946, 1360, 1617, 557, 544, 591, 212,
     235, 1261, 1, 85, 274, 1647, 49, 4016, 1, 1153, 484, 730, 49, 879, 341, 535, 1130, 0, 144, 801,
     1, 1578, 2256, 1505, 1396, 669, 193, 295, 558, 540, 269, 1073, 1, 899, 143, 1276, 1234, 196,
     87, 385, 272, 176, 1228, 1500, 3386, 1891, 1272, 711, 0, 771, 1, 517, 939, 158, 139, 1473, 638,
     40, 672, 428, 2803, 3131, 1, 40, 2140, 2033, 124, 3237, 1799, 3658, 139, 2823, 1624, 1050, 1,
     3565, 411, 419, 1408, 594, 522, 1135, 414, 130, 4047, 1536, 374, 487, 245, 356, 548, 245, 0,
     1504, 264, 422, 976, 408, 632, 712, 1287, 516, 172, 1896, 2408, 1661, 1254, 5304, 3182, 0]
    [11, 111, 251, 288, 306, 323, 326, 331, 332, 477, 659, 747, 750, 763, 815, 817, 819, 831, 846,
     898, 925, 937, 998, 1001, 1006, 1010, 1051, 1053, 1087, 1278, 1322, 1338, 1401, 1414, 1416,
     1423, 1506, 1547, 1566, 1713, 1731, 1771, 1782, 1790, 1816, 1817, 1855, 1934, 1947, 1953, 1980,
     1987, 1998, 2018, 2043, 2061, 2067, 2095, 2126, 2170, 2187] ?_ ?_
  · decide +kernel
  · decide +kernel

lemma initial_range (n : ℕ) (hn : 0 < n) (hu : n ≤ 2187) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ M m + M n := by
  rcases small_examples n hn (by omega) with h | h
  · exact h
  · exact cofactor_examples n h

/-- The first open question involves just four integers at each index. Is there
a prime factor above n in the prescribed residue class for at least one of the
two coefficients 1 and 3? Only the indices beyond the verified table occur. -/
def H1 : Prop := ∀ n : ℕ, 2187 < n →
  let a := (-3 : ℤ) ^ (n - 2) * M n
  let hit := fun (c p : ℕ) => n < p ∧ p.Prime ∧
    (p : ℤ) ∣ a + (if p % 3 = 1 then (1 : ℤ) else -1) * c * M (n - 3)
  (∃ p, hit 1 p) ∨ (∃ p, hit 3 p)

/-- The second question concerns the exceptional indices where only the second
coefficient has matching factors, and all of them fail the ternary test.
Seek a squarefree integer at most n cubed satisfying only local digit tests.
The upper bound and squarefreeness are conjectural features of this approach. -/
def H2 : Prop := ∀ n : ℕ, 2187 < n →
  let a := (-3 : ℤ) ^ (n - 2) * M n
  let hit := fun (c p : ℕ) => n < p ∧ p.Prime ∧
    (p : ℤ) ∣ a + (if p % 3 = 1 then (1 : ℤ) else -1) * c * M (n - 3)
  let compatible := fun (p : ℕ) =>
    (2 ∈ Nat.digits 3 ((n + 2) / 3) ↔ 2 ∈ Nat.digits 3 (p - n / 3)) ∧
      (n % 3 = 0 → 2 ∈ Nat.digits 3 ((n + 2) / 3))
  let t := fun (b : ℕ) => ∑ j ∈ range (b + 1), b.choose (2 * j) * j.centralBinom
  (¬ ∃ p, hit 1 p) → (∃ p, hit 3 p) → (∀ p, hit 3 p → ¬ compatible p) →
  ∃ d : ℕ, n < d ∧ d ≤ n ^ 3 ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors,
    if r = 2 then
      padicValNat 2 ((d - n) / 2 + 1) ≡ padicValNat 2 (n / 2 + 1) [MOD 2]
    else
      let u := fun j => ((Nat.digits r j).map t).prod
      3 * u (d - n) + 2 * u (d - n + 1) + 2 * M n ≡ u (d - n + 2) [MOD r]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248137.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 2187 with hs | hs
  · exact initial_range n hn hs
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let hit := fun (c p : ℕ) => k + 3 < p ∧ p.Prime ∧
    (p : ℤ) ∣ (-3 : ℤ) ^ (k + 1) * M (k + 3) +
      (if p % 3 = 1 then (1 : ℤ) else -1) * c * M k
  let compatible := fun (p : ℕ) =>
    (2 ∈ Nat.digits 3 ((k + 5) / 3) ↔ 2 ∈ Nat.digits 3 (p - (k + 3) / 3)) ∧
      ((k + 3) % 3 = 0 → 2 ∈ Nat.digits 3 ((k + 5) / 3))
  by_cases h : ∃ p, hit 1 p
  · obtain ⟨p, hl, hp, hd⟩ := h
    exact prime_case hp hl (by simpa only [Nat.cast_one, mul_one] using hd)
  have hg : ∃ p, hit 3 p := (h₁ _ hs).resolve_left h
  by_cases ht : ∃ p, hit 3 p ∧ compatible p
  · obtain ⟨p, ⟨hl, hp, hd⟩, hc⟩ := ht
    exact triple_case hp hl (by simpa only [Nat.cast_ofNat] using hd) hc
  obtain ⟨d, hlt, _, hsq, hlocal⟩ := h₂ _ hs h hg (fun p hp hc => ht ⟨p, hp, hc⟩)
  refine ⟨d - (k + 3), by omega, ?_⟩
  rw [Nat.sub_add_cancel hlt.le]
  exact (squarefree_digits hsq _ (fun _ => rfl) _ _).mpr hlocal

end OMA.R_oeis_a248137_R1
