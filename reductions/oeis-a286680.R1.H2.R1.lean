import OMAReductions.R_oeis_a286680_R1

namespace OMA.R_oeis_a286680_R1_H2_R1

/-- The new modular witnesses, recorded as (divisor, residue, exponent index). -/
private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(29, 4, 1), (29, 6, 2), (29, 14, 0), (29, 22, 1), (31, 11, 1),
   (31, 13, 3), (31, 15, 0), (31, 17, 1), (37, 3, 2), (37, 4, 2),
   (37, 18, 0), (37, 21, 6), (41, 4, 4), (41, 5, 1), (41, 18, 2),
   (41, 20, 0), (41, 23, 5), (41, 25, 5), (41, 33, 1), (43, 21, 0),
   (43, 28, 4), (47, 19, 6), (47, 23, 0), (47, 29, 6), (47, 35, 3),
   (53, 17, 2), (53, 26, 0), (53, 38, 5), (53, 40, 2), (53, 43, 5),
   (59, 18, 3), (59, 24, 1), (59, 29, 0), (59, 31, 2), (59, 32, 1),
   (59, 44, 6), (59, 47, 4), (59, 54, 5), (61, 5, 4), (61, 16, 1),
   (61, 27, 3), (61, 30, 0), (61, 42, 1), (61, 52, 2), (67, 18, 6),
   (67, 20, 2), (67, 31, 4), (67, 33, 0), (67, 48, 4), (67, 50, 4),
   (67, 52, 4), (67, 58, 2), (71, 7, 1), (71, 35, 0), (71, 42, 4),
   (71, 55, 4), (71, 59, 3), (71, 61, 1), (71, 68, 4), (73, 18, 4),
   (73, 36, 0), (73, 65, 4), (79, 14, 2), (79, 28, 1), (79, 39, 0),
   (79, 48, 1), (79, 61, 2), (79, 75, 3)]

private def valid (t : ℕ × ℕ × ℕ) : Prop :=
  2 ≤ t.1 ∧ t.1 ≤ 79 ∧ t.2.2 ≤ 6 ∧
    ((1 + t.2.1) ^ 2 ^ t.2.2 + t.2.1) % t.1 = 0

private instance (t : ℕ × ℕ × ℕ) : Decidable (valid t) := by
  unfold valid
  infer_instance

private theorem valid_table : witnesses.all (fun t => decide (valid t)) = true := by
  decide +kernel

private def covered (n : ℕ) : Prop := ∃ t ∈ witnesses, n % t.1 = t.2.1

private theorem cover_case (n : ℕ) (hn : 80 ≤ n) (hc : covered n) :
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1 + n) ^ 2 ^ m + n).Prime := by
  obtain ⟨t, ht, hr⟩ := hc
  have hv : valid t := of_decide_eq_true (List.all_eq_true.mp valid_table t ht)
  rcases hv with ⟨h2, h79, h6, hm⟩
  have hres : n ≡ t.2.1 [MOD t.1] := by
    have hc := (Nat.mod_modEq n t.1).symm
    rw [hr] at hc
    exact hc
  have hval : ((1 + n) ^ 2 ^ t.2.2 + n) ≡
      ((1 + t.2.1) ^ 2 ^ t.2.2 + t.2.1) [MOD t.1] :=
    ((hres.add_left 1).pow (2 ^ t.2.2)).add hres
  have hz : ((1 + t.2.1) ^ 2 ^ t.2.2 + t.2.1) ≡ 0 [MOD t.1] := by
    simpa only [Nat.ModEq, Nat.zero_mod] using hm
  have hd := Nat.modEq_zero_iff_dvd.mp (hval.trans hz)
  exact ⟨t.2.2, h6, Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)⟩

/-- The only small input left by the previously merged odd-input sieve. -/
private theorem small (n : ℕ) (hn : n < 80) :
    n % 2 = 1 →
    n % 3 ≠ 1 →
    n % 5 ≠ 1 →
    n % 5 ≠ 2 →
    n % 7 ≠ 3 →
    n % 11 ≠ 2 →
    n % 11 ≠ 5 →
    n % 11 ≠ 6 →
    n % 11 ≠ 7 →
    n % 11 ≠ 8 →
    n % 13 ≠ 6 →
    n % 13 ≠ 10 →
    n % 17 ≠ 1 →
    n % 17 ≠ 4 →
    n % 17 ≠ 8 →
    n % 19 ≠ 2 →
    n % 19 ≠ 3 →
    n % 19 ≠ 9 →
    n % 19 ≠ 13 →
    n % 19 ≠ 14 →
    n % 19 ≠ 15 →
    n % 23 ≠ 5 →
    n % 23 ≠ 7 →
    n % 23 ≠ 10 →
    n % 23 ≠ 11 →
    n % 23 ≠ 14 →
    n % 23 ≠ 15 →
    n % 23 ≠ 20 →
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1 + n) ^ 2 ^ m + n).Prime := by
  intro hOdd h3_1 h5_1 h5_2 h7_3 h11_2 h11_5 h11_6 h11_7 h11_8 h13_6 h13_10 h17_1 h17_4 h17_8 h19_2 h19_3 h19_9 h19_13 h19_14 h19_15 h23_5 h23_7 h23_10 h23_11 h23_14 h23_15 h23_20
  have h65 : n = 65 := by
    interval_cases n <;> omega
  subst n
  exact ⟨2, by decide, Nat.not_prime_of_dvd_of_lt (m := 631)
    (by decide) (by decide) (by decide)⟩

/-- The uncovered odd inputs congruent to 1 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 80 ≤ n → n % 4 = 1 → ¬ covered n →
    n % 2 = 1 →
    n % 3 ≠ 1 →
    n % 5 ≠ 1 →
    n % 5 ≠ 2 →
    n % 7 ≠ 3 →
    n % 11 ≠ 2 →
    n % 11 ≠ 5 →
    n % 11 ≠ 6 →
    n % 11 ≠ 7 →
    n % 11 ≠ 8 →
    n % 13 ≠ 6 →
    n % 13 ≠ 10 →
    n % 17 ≠ 1 →
    n % 17 ≠ 4 →
    n % 17 ≠ 8 →
    n % 19 ≠ 2 →
    n % 19 ≠ 3 →
    n % 19 ≠ 9 →
    n % 19 ≠ 13 →
    n % 19 ≠ 14 →
    n % 19 ≠ 15 →
    n % 23 ≠ 5 →
    n % 23 ≠ 7 →
    n % 23 ≠ 10 →
    n % 23 ≠ 11 →
    n % 23 ≠ 14 →
    n % 23 ≠ 15 →
    n % 23 ≠ 20 →
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1+n)^2^m+n).Prime

/-- The uncovered odd inputs congruent to 3 modulo 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 ≤ n → n % 4 = 3 → ¬ covered n →
    n % 2 = 1 →
    n % 3 ≠ 1 →
    n % 5 ≠ 1 →
    n % 5 ≠ 2 →
    n % 7 ≠ 3 →
    n % 11 ≠ 2 →
    n % 11 ≠ 5 →
    n % 11 ≠ 6 →
    n % 11 ≠ 7 →
    n % 11 ≠ 8 →
    n % 13 ≠ 6 →
    n % 13 ≠ 10 →
    n % 17 ≠ 1 →
    n % 17 ≠ 4 →
    n % 17 ≠ 8 →
    n % 19 ≠ 2 →
    n % 19 ≠ 3 →
    n % 19 ≠ 9 →
    n % 19 ≠ 13 →
    n % 19 ≠ 14 →
    n % 19 ≠ 15 →
    n % 23 ≠ 5 →
    n % 23 ≠ 7 →
    n % 23 ≠ 10 →
    n % 23 ≠ 11 →
    n % 23 ≠ 14 →
    n % 23 ≠ 15 →
    n % 23 ≠ 20 →
    ∃ m : ℕ, m ≤ 6 ∧ ¬ ((1+n)^2^m+n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a286680_R1.H2 := by
  intro h1 h2 n hOdd h3_1 h5_1 h5_2 h7_3 h11_2 h11_5 h11_6 h11_7 h11_8 h13_6 h13_10 h17_1 h17_4 h17_8 h19_2 h19_3 h19_9 h19_13 h19_14 h19_15 h23_5 h23_7 h23_10 h23_11 h23_14 h23_15 h23_20
  by_cases h80 : n < 80
  · exact small n h80 hOdd h3_1 h5_1 h5_2 h7_3 h11_2 h11_5 h11_6 h11_7 h11_8 h13_6 h13_10 h17_1 h17_4 h17_8 h19_2 h19_3 h19_9 h19_13 h19_14 h19_15 h23_5 h23_7 h23_10 h23_11 h23_14 h23_15 h23_20
  · have hge : 80 ≤ n := by omega
    by_cases hc : covered n
    · exact cover_case n hge hc
    · by_cases h4 : n % 4 = 1
      · exact h1 n hge h4 hc hOdd h3_1 h5_1 h5_2 h7_3 h11_2 h11_5 h11_6 h11_7 h11_8 h13_6 h13_10 h17_1 h17_4 h17_8 h19_2 h19_3 h19_9 h19_13 h19_14 h19_15 h23_5 h23_7 h23_10 h23_11 h23_14 h23_15 h23_20
      · have h43 : n % 4 = 3 := by omega
        exact h2 n hge h43 hc hOdd h3_1 h5_1 h5_2 h7_3 h11_2 h11_5 h11_6 h11_7 h11_8 h13_6 h13_10 h17_1 h17_4 h17_8 h19_2 h19_3 h19_9 h19_13 h19_14 h19_15 h23_5 h23_7 h23_10 h23_11 h23_14 h23_15 h23_20

end OMA.R_oeis_a286680_R1_H2_R1
