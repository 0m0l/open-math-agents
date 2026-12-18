import OMAReductions.R_oeis_a065657_R1_H2_R1

namespace OMA.R_oeis_a065657_R1_H2_R1_H2_R1

open OMA.S_oeis_a065657
open Finset

private theorem golden_bounds : (809 / 500 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 13 / 8 := by
  have hlo : (559 / 250 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (9 / 4 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem totient_candidate (t : ℕ) : (3417 * 3 ^ t).totient = 2112 * 3 ^ t := by
  induction t with
  | zero =>
    change (3417 : ℕ).totient = 2112
    rw [show (3417 : ℕ) = 3 * (17 * 67) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (17 * 67)),
      Nat.totient_mul (by decide : (17 : ℕ).Coprime 67),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 17),
      Nat.totient_prime (by decide : Nat.Prime 67)]
  | succ t ih =>
    have hd : 3 ∣ 3417 * 3 ^ t := dvd_mul_of_dvd_left (by decide : (3 : ℕ) ∣ 3417) _
    calc
      (3417 * 3 ^ (t + 1)).totient = (3 * (3417 * 3 ^ t)).totient := by
        congr 1
        rw [pow_succ]
        ring
      _ = 3 * (3417 * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = 2112 * 3 ^ (t + 1) := by
        rw [ih, pow_succ]
        ring

private theorem candidate_distance (t : ℕ) :
    OMA.S_oeis_a065657.dist (3417 * 3 ^ t) = Real.goldenRatio - 1139 / 704 := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_candidate]
  push_cast
  have hr : ((3417 : ℝ) * 3 ^ t) / (2112 * 3 ^ t) = 1139 / 704 := by
    field_simp [pow_ne_zero t (by norm_num : (3 : ℝ) ≠ 0)] <;> ring
  have hneg : (1139 / 704 : ℝ) - Real.goldenRatio ≤ 0 := by linarith [golden_bounds.1]
  rw [hr, abs_of_nonpos hneg, neg_sub]

/-- Every digit interval from four digits onward contains a number of the form
3417 times a power of three. Its totient quotient is always 1139/704. -/
private theorem digit_candidate {r : ℕ} (hr : 4 ≤ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ 3417 * 3 ^ t ∧ 3417 * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ 3417 * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (by omega : 3 ^ t ≤ 3417 * 3 ^ t)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    have hcap : 10000 ≤ (10 : ℕ) ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    simpa [he] using (show (3417 : ℕ) < 10 ^ r by omega)
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : 3417 * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      3417 * 3 ^ (j + 1) = 3 * (3417 * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)

private def weight (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem weight_nonneg (q : ℕ) : 0 ≤ weight q := by
  by_cases h : q = 0
  · simp [weight, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [weight, one_div] using sub_nonneg.mpr hi

private theorem weight_le_one (q : ℕ) : weight q ≤ 1 :=
  sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))

private theorem weight_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    weight p ≤ weight q := by
  have h : (1 : ℚ) / q ≤ 1 / p := one_div_le_one_div_of_le
    (by exact_mod_cast hp) (by exact_mod_cast hpq)
  simpa [weight, one_div] using sub_le_sub_left h 1

/-- Use the individual factors of the small exceptional primes. Every other
factor is bounded below by the cutoff weight. -/
private theorem weight_product_bound {s small : Finset ℕ} {c : ℚ} {n : ℕ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcard : s.card ≤ n)
    (hsmall : ∀ q ∈ small, weight q ≤ c)
    (hlarge : ∀ q ∈ s, q ∉ small → c ≤ weight q) :
    c ^ n * (∏ q ∈ small, weight q / c) ≤ ∏ q ∈ s, weight q := by
  let correction (q : ℕ) := if q ∈ small then weight q / c else 1
  have hpos (q : ℕ) : 0 ≤ correction q := by
    by_cases hq : q ∈ small
    · simpa only [correction, if_pos hq] using div_nonneg (weight_nonneg q) hc0.le
    · simp [correction, hq]
  have hle (q : ℕ) : correction q ≤ 1 := by
    by_cases hq : q ∈ small
    · simp only [correction, if_pos hq]
      exact (div_le_iff₀ hc0).2 (by simpa using hsmall q hq)
    · simp [correction, hq]
  have hsmall' : (∏ q ∈ small, correction q) = ∏ q ∈ small, weight q / c := by
    exact Finset.prod_congr rfl fun q hq => by simp [correction, hq]
  have hunion : (∏ q ∈ small, correction q) = ∏ q ∈ s ∪ small, correction q :=
    Finset.prod_subset Finset.subset_union_right (fun q _ hq => by simp [correction, hq])
  have hcorr : (∏ q ∈ small, weight q / c) ≤ ∏ q ∈ s, correction q := by
    rw [← hsmall', hunion]
    exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
      (fun q _ => hpos q) (fun q _ _ => hle q)
  calc
    _ ≤ c ^ s.card * (∏ q ∈ s, correction q) :=
      mul_le_mul (pow_le_pow_of_le_one hc0.le hc1 hcard) hcorr
        (Finset.prod_nonneg fun q _ => div_nonneg (weight_nonneg q) hc0.le)
        (pow_nonneg hc0.le _)
    _ = ∏ q ∈ s, c * correction q := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun q _ => mul_nonneg hc0.le (hpos q))
      intro q hq
      by_cases hq' : q ∈ small
      · simp only [correction, if_pos hq']
        exact (by field_simp [hc0.ne'] : c * (weight q / c) = weight q).le
      · simpa only [correction, if_neg hq', mul_one] using hlarge q hq hq'

private theorem primes_below_seventeen : ∀ q : Fin 17, q.val.Prime →
    q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val ∈ ({7, 11, 13} : Finset ℕ) := by decide

private theorem product_at_most_five_no_five {m : ℕ}
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hcard : m.primeFactors.card ≤ 5) : (200 / 323 : ℚ) ≤ ∏ q ∈ m.primeFactors, weight q := by
  refine le_trans ?_ (weight_product_bound (small := {7, 11, 13}) (c := 16 / 17)
    (by norm_num) (by norm_num) hcard ?_ ?_)
  · rw [Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.prod_pair (by decide : (11 : ℕ) ≠ 13)]
    norm_num [weight]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num [weight]
  · intro q hq hnot
    have hqMin : 17 ≤ q := by
      by_contra! h
      rcases primes_below_seventeen ⟨q, h⟩ (Nat.prime_of_mem_primeFactors hq) with h | h | h | h
      · exact h2 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact h5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact hnot h
    calc
      (16 / 17 : ℚ) = weight 17 := by norm_num [weight]
      _ ≤ _ := weight_mono (by decide) hqMin

private theorem quotient_small_of_product {m : ℕ} (hm : 0 < m)
    (hprod : (200 / 323 : ℚ) ≤ ∏ q ∈ m.primeFactors, weight q) :
    (m : ℝ) / (m.totient : ℝ) ≤ 323 / 200 := by
  have he := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ q ∈ m.primeFactors, weight q at he
  have h := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (m : ℚ))
  rw [← he] at h
  have hn : 200 * m ≤ 323 * m.totient := by
    have hq : (200 : ℚ) * m ≤ 323 * (m.totient : ℚ) := by linarith
    exact_mod_cast hq
  have hR : (200 : ℝ) * m ≤ 323 * (m.totient : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  exact (div_le_iff₀ hpos).2 (by linarith)

private def primesWithoutSmall : Finset ℕ := {11, 13, 17, 19, 23, 29, 31, 37, 41, 43}

private theorem primes_below_forty_seven : ∀ q : Fin 47, q.val.Prime →
    q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 ∨ q.val ∈ primesWithoutSmall := by decide

private theorem product_at_most_ten_no_seven {m : ℕ}
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) (h7 : ¬ 7 ∣ m)
    (hcard : m.primeFactors.card ≤ 10) : (200 / 323 : ℚ) ≤ ∏ q ∈ m.primeFactors, weight q := by
  refine le_trans ?_ (weight_product_bound (small := primesWithoutSmall) (c := 46 / 47)
    (by norm_num) (by norm_num) hcard ?_ ?_)
  · unfold primesWithoutSmall
    rw [Finset.prod_insert (by decide : (11 : ℕ) ∉ ({13, 17, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (13 : ℕ) ∉ ({17, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (17 : ℕ) ∉ ({19, 23, 29, 31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (19 : ℕ) ∉ ({23, 29, 31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (23 : ℕ) ∉ ({29, 31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (29 : ℕ) ∉ ({31, 37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (31 : ℕ) ∉ ({37, 41, 43} : Finset ℕ)),
      Finset.prod_insert (by decide : (37 : ℕ) ∉ ({41, 43} : Finset ℕ)),
      Finset.prod_pair (by decide : (41 : ℕ) ≠ 43)]
    norm_num [weight]
  · intro q hq
    simp only [primesWithoutSmall, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · intro q hq hnot
    have hqMin : 47 ≤ q := by
      by_contra! h
      rcases primes_below_forty_seven ⟨q, h⟩ (Nat.prime_of_mem_primeFactors hq) with h | h | h | h | h
      · exact h2 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact h5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact h7 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      · exact hnot h
    calc
      (46 / 47 : ℚ) = weight 47 := by norm_num [weight]
      _ ≤ _ := weight_mono (by decide) hqMin

private theorem minimizer_quotient_lower {r m : ℕ} (hr : 4 ≤ r) (hm : m ∈ M r) :
    323 / 200 < (m : ℝ) / (m.totient : ℝ) := by
  obtain ⟨t, hlo, hhi⟩ := digit_candidate hr
  have hmin := hm.2.2 (3417 * 3 ^ t) hlo hhi
  rw [candidate_distance] at hmin
  unfold OMA.S_oeis_a065657.dist at hmin
  have h := (abs_le.mp hmin).1
  linarith

/-- Without five, a minimizer divisible by seven needs at least six prime factors. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ m ∈ M r,
    ¬ 2 ∣ m → ¬ 5 ∣ m → 7 ∣ m → 6 ≤ m.primeFactors.card → 3 ∣ m

/-- Without either five or seven, a counterexample needs at least eleven prime factors. -/
def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ m ∈ M r,
    ¬ 2 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → 11 ≤ m.primeFactors.card → 3 ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a065657_R1_H2_R1.H2 := by
  intro hSeven hNoSeven r hr m hm h2 _ h5
  have hquot := minimizer_quotient_lower hr hm
  have hmpos : 0 < m := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hm.1
  by_cases h3 : 3 ∣ m
  · exact h3
  by_cases h7 : 7 ∣ m
  · apply hSeven r hr m hm h2 h5 h7
    by_contra! h
    exact hquot.not_ge
      (quotient_small_of_product hmpos (product_at_most_five_no_five h2 h3 h5 (by omega)))
  · apply hNoSeven r hr m hm h2 h5 h7
    by_contra! h
    exact hquot.not_ge
      (quotient_small_of_product hmpos (product_at_most_ten_no_seven h2 h3 h5 h7 (by omega)))

end OMA.R_oeis_a065657_R1_H2_R1_H2_R1

