import OMAStatements.S_oeis_a242195

-- Reduction oeis-a242195.R1 of A242195 (primitive prime divisors of tangent numbers).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write B_m for the Bernoulli numbers and N_m for the numerator of B_m.
-- What is proved here, with no gaps:
-- (a) Criterion. Let n ≥ 1 and let q be a prime with 2n + 1 < q. For every j ≤ n, q - 1 does not
--     divide 2j, so by von Staudt-Clausen q does not divide the denominator of B_2j, and q > 2j.
--     Hence q divides T_j if and only if q divides (2^(2j) - 1) * N_2j. So q is a prime divisor of
--     T_n dividing no earlier T_k as soon as q | (2^(2n) - 1) N_2n and q ∤ (2^(2k) - 1) N_2k for
--     1 ≤ k < n. (Lemma `dvd_T_iff`; this holds even if some B_2k were zero.)
-- (b) The cases n = 4, 5, 6, with q = 17, 31 and 691, from the exact values of B_2, ..., B_12.
--     For n = 6 no primitive prime of 2^12 - 1 works (the only one is 13 = 2n + 1); 691 comes from N_12.
-- (c) a n is prime as soon as S n is nonempty (a n is then the least element of S n).
-- What is left: H1 (the criterion has a witness for 7 ≤ n ≤ 120, a finite check) and H2 (for
-- n > 120, some primitive prime q > 2n + 1 of 2^(2n) - 1 divides none of N_2, ..., N_(2n-2), that is,
-- (q, 2k) is not an irregular pair for any k < n).

namespace OMA.R_oeis_a242195_R1

open OMA.S_oeis_a242195

/-- For 7 ≤ n ≤ 120 there is a prime q > 2n + 1 dividing (2^(2n) - 1) N_2n but no
(2^(2k) - 1) N_2k with 1 ≤ k < n. This is a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 120 → ∃ q : ℕ, q.Prime ∧ 2 * n + 1 < q ∧
    (q : ℤ) ∣ (2 ^ (2 * n) - 1) * (bernoulli (2 * n)).num ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ¬ (q : ℤ) ∣ (2 ^ (2 * k) - 1) * (bernoulli (2 * k)).num

/-- For n > 120 some primitive prime divisor q > 2n + 1 of 2^(2n) - 1 divides none of the
Bernoulli numerators N_2, ..., N_(2n-2). -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → ∃ q : ℕ, q.Prime ∧ 2 * n + 1 < q ∧ (q : ℤ) ∣ 2 ^ (2 * n) - 1 ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ¬ (q : ℤ) ∣ 2 ^ (2 * k) - 1 ∧ ¬ (q : ℤ) ∣ (bernoulli (2 * k)).num

/-- A prime `q` with `2j+1 < q` does not divide the denominator of `B_{2j}` (von Staudt-Clausen). -/
theorem not_dvd_den (j q : ℕ) (hq : q.Prime) (hlt : 2 * j + 1 < q) :
    ¬ q ∣ (bernoulli (2 * j)).den := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
  set F := (Finset.range (2 * j + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * j)
  set s : ℚ := ∑ p ∈ F, (1 : ℚ) / p
  have hB : bernoulli (2 * j) = -s + (z : ℚ) := by rw [hz]; ring
  intro hdvd
  have h1 : (bernoulli (2 * j)).den ∣ s.den := by
    have h := Rat.add_den_dvd (-s) (z : ℚ)
    rw [← hB, Rat.neg_den, Rat.den_intCast, mul_one] at h
    exact h
  have h2 : s.den ∣ ∏ p ∈ F, ((1 : ℚ) / p).den := Finset.Rat.den_sum_dvd_prod_den _ _
  have h3 : q ∣ ∏ p ∈ F, ((1 : ℚ) / p).den := dvd_trans hdvd (dvd_trans h1 h2)
  obtain ⟨p, hpF, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
  have hpF' := Finset.mem_filter.1 hpF
  have hp : p.Prime := hpF'.2.1
  have hpr : p < 2 * j + 2 := Finset.mem_range.1 hpF'.1
  rw [one_div, Rat.inv_natCast_den_of_pos hp.pos] at hqp
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
  omega

/-- Divisibility of the numerator of `A / C` by a prime that does not divide `C > 0`. -/
theorem num_dvd_iff (A C : ℤ) (q : ℕ) (hq : q.Prime) (hC : 0 < C) (hqC : ¬ (q : ℤ) ∣ C) :
    (q : ℤ) ∣ ((A : ℚ) / (C : ℚ)).num ↔ (q : ℤ) ∣ A := by
  set x : ℚ := (A : ℚ) / (C : ℚ) with hx
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hden : (x.den : ℤ) ∣ C := by
    have := Rat.den_dvd A C
    rwa [Rat.divInt_eq_div] at this
  have hqden : ¬ (q : ℤ) ∣ (x.den : ℤ) := fun h => hqC (dvd_trans h hden)
  have hcross : x.num * C = A * (x.den : ℤ) := by
    have h1 : (x.num : ℚ) / (x.den : ℚ) = (A : ℚ) / (C : ℚ) := by rw [Rat.num_div_den]
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hc : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
    rw [div_eq_div_iff hd hc] at h1
    exact_mod_cast h1
  constructor
  · intro h
    have : (q : ℤ) ∣ A * (x.den : ℤ) := hcross ▸ dvd_mul_of_dvd_left h C
    rcases hqz.dvd_or_dvd this with h' | h'
    · exact h'
    · exact absurd h' hqden
  · intro h
    have : (q : ℤ) ∣ x.num * C := hcross ▸ dvd_mul_of_dvd_left h _
    rcases hqz.dvd_or_dvd this with h' | h'
    · exact h'
    · exact absurd h' hqC

/-- The criterion (a): for a prime `q > 2j+1`, `q ∣ T j ↔ q ∣ (2^(2j) - 1) N_{2j}`. -/
theorem dvd_T_iff (j q : ℕ) (hj : 1 ≤ j) (hq : q.Prime) (hlt : 2 * j + 1 < q) :
    q ∣ T j ↔ (q : ℤ) ∣ (2 ^ (2 * j) - 1) * (bernoulli (2 * j)).num := by
  set B := bernoulli (2 * j) with hBdef
  set A : ℤ := (2 : ℤ) ^ (2 * j) * ((2 : ℤ) ^ (2 * j) - 1) * |B.num| with hA
  set C : ℤ := (B.den : ℤ) * (2 * j) with hCdef
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hx : (2 : ℚ) ^ (2 * j) * ((2 : ℚ) ^ (2 * j) - 1) * |bernoulli (2 * j)| / (2 * j : ℚ) =
      (A : ℚ) / (C : ℚ) := by
    have hB : |B| = |(B.num : ℚ)| / (B.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den B]
      rw [abs_div, Nat.abs_cast]
    simp only [← hBdef, hB, hA, hCdef]
    push_cast
    ring
  have hC : 0 < C := by
    have : 0 < (B.den : ℤ) := by exact_mod_cast B.den_pos
    have : (0 : ℤ) < 2 * j := by omega
    positivity
  have hA0 : 0 ≤ A := by
    have : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * j) - 1 := by
      have : (1 : ℤ) ≤ 2 ^ (2 * j) := one_le_pow₀ (by norm_num)
      linarith
    positivity
  have hqC : ¬ (q : ℤ) ∣ C := by
    intro h
    rcases hqz.dvd_or_dvd h with h' | h'
    · exact not_dvd_den j q hq hlt (Int.natCast_dvd_natCast.1 h')
    · have h2 : q ∣ 2 * j := by exact_mod_cast h'
      have := Nat.le_of_dvd (by omega) h2
      omega
  have hq2 : ¬ (q : ℤ) ∣ (2 : ℤ) ^ (2 * j) := by
    intro h
    have h2 := hqz.dvd_of_dvd_pow h
    have : q ∣ 2 := by exact_mod_cast h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hAiff : (q : ℤ) ∣ A ↔ (q : ℤ) ∣ (2 ^ (2 * j) - 1) * B.num := by
    rw [hA, mul_assoc, hqz.dvd_mul, hqz.dvd_mul, hqz.dvd_mul, dvd_abs]
    tauto
  have hnum0 : 0 ≤ ((A : ℚ) / (C : ℚ)).num :=
    Rat.num_nonneg.2 (div_nonneg (by exact_mod_cast hA0) (by exact_mod_cast hC.le))
  unfold T
  rw [hx, ← hAiff, ← num_dvd_iff A C q hq hC hqC]
  constructor
  · intro h
    have : ((q : ℕ) : ℤ) ∣ ((((A : ℚ) / (C : ℚ)).num.toNat : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h
    rwa [Int.toNat_of_nonneg hnum0] at this
  · intro h
    apply Int.natCast_dvd_natCast.1
    rwa [Int.toNat_of_nonneg hnum0]

/-- A witness for the criterion gives an element of `S n`. -/
theorem mem_S (n q : ℕ) (hn : 1 ≤ n) (hq : q.Prime) (hlt : 2 * n + 1 < q)
    (hdvd : (q : ℤ) ∣ (2 ^ (2 * n) - 1) * (bernoulli (2 * n)).num)
    (hk : ∀ k : ℕ, 1 ≤ k → k < n → ¬ (q : ℤ) ∣ (2 ^ (2 * k) - 1) * (bernoulli (2 * k)).num) :
    q ∈ S n := by
  refine ⟨hq, (dvd_T_iff n q hn hq hlt).2 hdvd, fun k hk1 hkn h => ?_⟩
  exact hk k hk1 hkn ((dvd_T_iff k q hk1 hq (by omega)).1 h)

/-- (c): `a n` is prime once `S n` is nonempty. -/
theorem a_prime_of_nonempty (n : ℕ) (h : (S n).Nonempty) : (a n).Prime := by
  have hmem : sInf (S n) ∈ S n := Nat.sInf_mem h
  unfold a
  simpa [h] using hmem.1

theorem bern5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem bern7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem bern9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem bern11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem bern6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bern5, Nat.choose]
  norm_num

theorem bern8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bern5, bern6, bern7, Nat.choose]
  norm_num

theorem bern10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bern5, bern6, bern7, bern8, bern9, Nat.choose]
  norm_num

theorem bern12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bern5, bern6, bern7, bern8, bern9, bern10, bern11, Nat.choose]
  norm_num

theorem num_eq (m : ℕ) (hm : m ≠ 1) (a b : ℤ) (hb : 0 < b) (hab : Nat.Coprime a.natAbs b.natAbs)
    (h : bernoulli' m = (a : ℚ) / (b : ℚ)) : (bernoulli m).num = a := by
  rw [bernoulli_eq_bernoulli'_of_ne_one hm, h]
  exact Rat.num_div_eq_of_coprime hb hab

theorem num2 : (bernoulli 2).num = 1 :=
  num_eq 2 (by norm_num) 1 6 (by norm_num) (by decide) (by rw [bernoulli'_two]; norm_num)
theorem num4 : (bernoulli 4).num = -1 :=
  num_eq 4 (by norm_num) (-1) 30 (by norm_num) (by decide) (by rw [bernoulli'_four]; norm_num)
theorem num6 : (bernoulli 6).num = 1 :=
  num_eq 6 (by norm_num) 1 42 (by norm_num) (by decide) (by rw [bern6]; norm_num)
theorem num8 : (bernoulli 8).num = -1 :=
  num_eq 8 (by norm_num) (-1) 30 (by norm_num) (by decide) (by rw [bern8]; norm_num)
theorem num10 : (bernoulli 10).num = 5 :=
  num_eq 10 (by norm_num) 5 66 (by norm_num) (by decide) (by rw [bern10]; norm_num)
theorem num12 : (bernoulli 12).num = -691 :=
  num_eq 12 (by norm_num) (-691) 2730 (by norm_num) (by decide) (by rw [bern12]; norm_num)

/-- (b): the cases n = 4, 5, 6. -/
theorem small (n : ℕ) (h4 : 4 ≤ n) (h6 : n ≤ 6) : (S n).Nonempty := by
  interval_cases n
  · refine ⟨17, mem_S 4 17 (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
    · rw [num8]; norm_num
    · intro k hk1 hk
      interval_cases k <;> norm_num [num2, num4, num6]
  · refine ⟨31, mem_S 5 31 (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
    · rw [num10]; norm_num
    · intro k hk1 hk
      interval_cases k <;> norm_num [num2, num4, num6, num8]
  · refine ⟨691, mem_S 6 691 (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
    · rw [num12]; norm_num
    · intro k hk1 hk
      interval_cases k <;> norm_num [num2, num4, num6, num8, num10]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242195.main := by
  intro h1 h2 n hn
  apply a_prime_of_nonempty
  by_cases h6 : n ≤ 6
  · exact small n (by omega) h6
  by_cases h120 : n ≤ 120
  · obtain ⟨q, hq, hlt, hd, hk⟩ := h1 n (by omega) h120
    exact ⟨q, mem_S n q (by omega) hq hlt hd hk⟩
  · obtain ⟨q, hq, hlt, hd, hk⟩ := h2 n (by omega)
    refine ⟨q, mem_S n q (by omega) hq hlt (dvd_mul_of_dvd_left hd _) fun k hk1 hkn h => ?_⟩
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    rcases hqz.dvd_or_dvd h with h' | h'
    · exact (hk k hk1 hkn).1 h'
    · exact (hk k hk1 hkn).2 h'

end OMA.R_oeis_a242195_R1
