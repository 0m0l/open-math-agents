import OMAReductions.R_oeis_a250204_R1

-- The cases whose first successful exponent is greater than one.
private def witnessExponent (n : ℕ) : ℕ :=
  match n with
  | 15 | 28 | 31 | 36 | 43 | 50 | 57 | 60 | 65 | 71 | 82 | 85 | 88 | 92 | 98 | 108 | 116 => 2
  | 48 | 93 | 111 => 3
  | 8 | 22 | 78 | 80 | 113 => 4
  | 20 | 41 | 42 | 86 => 5
  | 106 => 6
  | 53 | 75 => 7
  | 67 => 8
  | 97 => 9
  | _ => 1

-- When n is prime, the Lucas test only needs the factors 2, 3, and n.
private lemma prime_mul_six_pow {n k : ℕ} (hn : n.Prime)
    (a : ZMod (n * 6 ^ k + 1))
    (h : a ^ (n * 6 ^ k) = 1)
    (h₂ : a ^ (n * 6 ^ k / 2) ≠ 1)
    (h₃ : a ^ (n * 6 ^ k / 3) ≠ 1)
    (hₙ : a ^ (n * 6 ^ k / n) ≠ 1) :
    (n * 6 ^ k + 1).Prime := by
  apply lucas_primality _ a
  · simpa only [Nat.add_sub_cancel] using h
  · simp only [Nat.add_sub_cancel]
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hn).mp hd]
    · have hd' : q ∣ 2 * 3 := hq.dvd_of_dvd_pow hd
      rcases hq.dvd_mul.mp hd' with hd₂ | hd₃
      · rwa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd₂]
      · rwa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd₃]

private lemma prime_112534273 : (112534273 : ℕ).Prime := by
  refine prime_mul_six_pow (n := 67) (k := 8) (by norm_num) 13 ?_ ?_ ?_ ?_
  all_goals reduce_mod_char
  all_goals decide

private lemma prime_977536513 : (977536513 : ℕ).Prime := by
  refine prime_mul_six_pow (n := 97) (k := 9) (by norm_num) 5 ?_ ?_ ?_ ?_
  all_goals reduce_mod_char
  all_goals decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n hn _ hmod hmax
  refine ⟨witnessExponent n, ?_⟩
  interval_cases n <;> try norm_num at hmod
  all_goals refine ⟨by decide, ?_⟩
  all_goals first
    | exact prime_112534273
    | exact prime_977536513
    | norm_num [witnessExponent]
