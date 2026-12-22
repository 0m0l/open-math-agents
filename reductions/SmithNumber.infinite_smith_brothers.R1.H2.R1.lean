import OMAReductions.R_SmithNumber_infinite_smith_brothers_R1

/-!
Use the consecutive products 48 · 433 and 5 · 4157 as the last five digits.
For 1 ≤ u ≤ 10^k the decimal blocks of (10^k - 1)u are u - 1 and its
k-digit complement. Thus the new prefix has digit sum 9k for each of
u = 5t, 48t, 240t. A pair of primes in the resulting affine family gives
two consecutive composite numbers with the required digit sums.
-/

namespace OMA.R_SmithNumber_infinite_smith_brothers_R1_H2_R1

open SmithNumber ArithmeticFunction Finset

lemma digit_step (d a : ℕ) (hd : d < 10) :
    digitSum 10 (d + 10 * a) = d + digitSum 10 a := by
  by_cases h : d ≠ 0 ∨ a ≠ 0
  · simp [digitSum, Nat.digits_add 10 (by decide) d a hd h]
  · push Not at h
    simp [h.1, h.2]

lemma join_blocks (k a b : ℕ) (ha : a < 10 ^ k) :
    digitSum 10 (a + 10 ^ k * b) = digitSum 10 a + digitSum 10 b := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this, digitSum]
  | succ k ih =>
    rw [pow_succ] at ha
    have h := ih (a / 10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr ha)
    have he : a + 10 ^ (k + 1) * b = a % 10 + 10 * (a / 10 + 10 ^ k * b) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div, pow_succ]
      ring
    have hs := digit_step (a % 10) (a / 10) (by omega)
    rw [Nat.mod_add_div] at hs
    rw [he, digit_step _ _ (by omega), h, hs, add_assoc]

lemma complement (k a b : ℕ) (h : a + b + 1 = 10 ^ k) :
    digitSum 10 a + digitSum 10 b = 9 * k := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at h
    simp [show a = 0 by omega, show b = 0 by omega, digitSum]
  | succ k ih =>
    rw [pow_succ] at h
    have ha := digit_step (a % 10) (a / 10) (by omega)
    have hb := digit_step (b % 10) (b / 10) (by omega)
    rw [Nat.mod_add_div] at ha hb
    have hc := ih (a / 10) (b / 10) (by omega)
    omega

lemma prefix_sum (k u : ℕ) (hu : 0 < u) (hu' : u ≤ 10 ^ k) :
    digitSum 10 ((10 ^ k - 1) * u) = 9 * k := by
  have he : (10 ^ k - 1) * u = 10 ^ k - u + 10 ^ k * (u - 1) := by
    rw [Nat.sub_mul, one_mul, Nat.mul_sub, mul_one]
    have := Nat.le_mul_of_pos_right (10 ^ k) hu
    omega
  rw [he, join_blocks k _ _ (by omega)]
  exact complement k _ _ (by omega)

lemma make_product (c p : ℕ) (hc : 2 ≤ c) (hp : p.Prime)
    (hs : digitSum 10 (c * p) = primeFactorsDigitSum 10 c + digitSum 10 p) :
    IsSmithNumber 10 (c * p) := by
  refine ⟨by decide, ⟨by nlinarith [hp.two_le],
    Nat.not_prime_of_mul_eq rfl (by omega) hp.ne_one⟩, ?_⟩
  have h := (Nat.perm_primeFactorsList_mul (by omega : c ≠ 0) hp.ne_zero).map (digitSum 10)
  rw [hs, primeFactorsDigitSum, primeFactorsDigitSum, h.sum_eq, List.map_append,
    List.sum_append, Nat.primeFactorsList_prime hp, List.map_singleton, List.sum_singleton]

lemma extend_pair (k t : ℕ) (ht : 1 ≤ t) (hl : 240 * t ≤ 10 ^ k)
    (hp : Nat.Prime (433 + 10 ^ 5 * ((10 ^ k - 1) * (5 * t))))
    (hq : Nat.Prime (4157 + 10 ^ 5 * ((10 ^ k - 1) * (48 * t)))) :
    ∃ n : ℕ, k ≤ n ∧ IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1) := by
  let p := 433 + 10 ^ 5 * ((10 ^ k - 1) * (5 * t))
  let q := 4157 + 10 ^ 5 * ((10 ^ k - 1) * (48 * t))
  have ep : 48 * p = 20784 + 10 ^ 5 * ((10 ^ k - 1) * (240 * t)) := by unfold p; ring
  have eq : 5 * q = 20785 + 10 ^ 5 * ((10 ^ k - 1) * (240 * t)) := by unfold q; ring
  refine ⟨48 * p, ?_, make_product 48 p (by decide) hp ?_, ?_⟩
  · have hk : k < 10 ^ k := Nat.lt_pow_self (by decide)
    have := Nat.le_mul_of_pos_right (10 ^ k - 1) (by omega : 0 < 240 * t)
    rw [ep]
    omega
  · rw [ep, join_blocks 5 _ _ (by decide), prefix_sum k _ (by omega) hl]
    unfold p
    rw [join_blocks 5 _ _ (by decide), prefix_sum k _ (by omega) (by omega)]
    have : digitSum 10 20784 = primeFactorsDigitSum 10 48 + digitSum 10 433 := by decide +kernel
    omega
  · rw [show 48 * p + 1 = 5 * q by rw [ep, eq]; omega]
    apply make_product 5 q (by decide) hq
    rw [eq, join_blocks 5 _ _ (by decide), prefix_sum k _ (by omega) hl]
    unfold q
    rw [join_blocks 5 _ _ (by decide), prefix_sum k _ (by omega) (by omega)]
    have : digitSum 10 20785 = primeFactorsDigitSum 10 5 + digitSum 10 4157 := by decide +kernel
    omega

lemma sign_of_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma sign_of_rough_composite {n : ℕ} (hn : 2 ≤ n) (hr : n < n.minFac ^ 3)
    (hc : ¬ n.Prime) : liouville n = 1 := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 2 ≤ m := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hprime : m.Prime := by
    by_contra h
    have hleast : p ≤ m.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
        (dvd_trans (Nat.minFac_dvd m) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
    apply hr.not_ge
    calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * m := Nat.mul_le_mul_left p
        ((Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) h))
      _ = n := hpm
  calc
    liouville n = liouville (p * m) := congrArg _ hpm.symm
    _ = 1 := by rw [liouville_apply_mul, sign_of_prime hp, sign_of_prime hprime]; norm_num

lemma signed_pair (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : p < p.minFac ^ 3 ∧ q < q.minFac ^ 3)
    (h : ¬ (p.Prime ∧ q.Prime)) : 0 ≤ liouville p + liouville q := by
  by_cases ha : p.Prime
  · rw [sign_of_prime ha, sign_of_rough_composite hq hr.2 (fun hb => h ⟨ha, hb⟩)]
    norm_num
  rw [sign_of_rough_composite hp hr.1 ha]
  by_cases hb : q.Prime
  · rw [sign_of_prime hb]
    norm_num
  rw [sign_of_rough_composite hq hr.2 hb]
  norm_num

/-- Arbitrarily large scales have more than k simultaneous survivors
after sieving both affine values up to their respective cube roots. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let P := fun t : ℕ => 433 + 10 ^ 5 * ((10 ^ k - 1) * (5 * t))
    let Q := fun t : ℕ => 4157 + 10 ^ 5 * ((10 ^ k - 1) * (48 * t))
    let R := (Icc 1 (10 ^ k / 240)).filter fun t =>
      P t < (P t).minFac ^ 3 ∧ Q t < (Q t).minFac ^ 3
    k < R.card

/-- A one-sided first moment bound for the two factor-count signs.
The additive error allows empty or sparse scales. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let P := fun t : ℕ => 433 + 10 ^ 5 * ((10 ^ k - 1) * (5 * t))
    let Q := fun t : ℕ => 4157 + 10 ^ 5 * ((10 ^ k - 1) * (48 * t))
    let R := (Icc 1 (10 ^ k / 240)).filter fun t =>
      P t < (P t).minFac ^ 3 ∧ Q t < (Q t).minFac ^ 3
    4 * (∑ t ∈ R, (liouville (P t) + liouville (Q t))) + (R.card : ℤ) ≤ (k : ℤ)

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R1.H2 := by
  rintro mass ⟨K, bias⟩
  let S := {n : ℕ | IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)}
  have hi : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨k, hk, hm⟩ := mass (max K (B + 1))
    let P := fun t : ℕ => 433 + 10 ^ 5 * ((10 ^ k - 1) * (5 * t))
    let Q := fun t : ℕ => 4157 + 10 ^ 5 * ((10 ^ k - 1) * (48 * t))
    let R := (Icc 1 (10 ^ k / 240)).filter fun t =>
      P t < (P t).minFac ^ 3 ∧ Q t < (Q t).minFac ^ 3
    change k < R.card at hm
    have hs : 4 * (∑ t ∈ R, (liouville (P t) + liouville (Q t))) +
        (R.card : ℤ) ≤ (k : ℤ) := bias k (by omega)
    have hit : ∃ t ∈ R, (P t).Prime ∧ (Q t).Prime := by
      by_contra h
      have hz : 0 ≤ ∑ t ∈ R, (liouville (P t) + liouville (Q t)) := by
        apply sum_nonneg
        intro t ht
        exact signed_pair (P t) (Q t) (by unfold P; omega) (by unfold Q; omega)
          (mem_filter.mp ht).2 (fun e => h ⟨t,ht,e⟩)
      omega
    obtain ⟨t, ht, hp, hq⟩ := hit
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp ht).1
    have hl := (Nat.le_div_iff_mul_le (by decide : 0 < 240)).mp hhi
    obtain ⟨n, hn, hpair⟩ := extend_pair k t hlo (by omega) hp hq
    exact ⟨n, hpair, by omega⟩
  intro m
  obtain ⟨T, hT, hf, he⟩ := hi.exists_subset_ncard_eq m
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, he ▸ ?_⟩
  exact Set.ncard_le_ncard (fun n hn => ⟨hT hn, Nat.lt_succ_of_le (hb hn)⟩)
    ((Set.finite_Iio _).inter_of_right _)

end OMA.R_SmithNumber_infinite_smith_brothers_R1_H2_R1
